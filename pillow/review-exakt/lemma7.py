# Lemma 7.1, (7.1), Lemma 7.2, Satz B.  Independent code.
import sys
from common import *
from flint import fmpz_mat, fmpz_poly
import mpmath as mp
import numpy as np

mp.mp.dps = 60


def chi_num(q, r, mu):
    k, A0, A1 = Fmat(q, r)
    if k == 0:
        return mp.mpc(1)
    return mp.det(mp.matrix([[A0[i][j] + mu * A1[i][j] for j in range(k)] for i in range(k)]))


def s_exact(q, r):
    """|chi_r(i)|^2 as det of the real 2k x 2k form"""
    k, A0, A1 = Fmat(q, r)
    if k == 0:
        return 1
    ent = []
    for i in range(k):
        ent += A0[i] + [-x for x in A1[i]]
    for i in range(k):
        ent += A1[i] + A0[i]
    return int(fmpz_mat(2 * k, 2 * k, ent).det())


def Pcoeffs(h, mu):
    """P_mu(w) = mu + w^(h-1) + w^h + mu w^(2h-1), lowest first"""
    c = [mp.mpc(0)] * (2 * h)
    c[0] += mu; c[h - 1] += 1; c[h] += 1; c[2 * h - 1] += mu
    return c


def roots_P(h, mu):
    c = Pcoeffs(h, mu)
    # start from numpy, polish with Newton
    r0 = np.roots([complex(x) for x in reversed(c)])
    def P(w): return sum(cc * w ** j for j, cc in enumerate(c))
    def dP(w): return sum(j * cc * w ** (j - 1) for j, cc in enumerate(c) if j)
    out = []
    for z in r0:
        w = mp.mpc(z)
        for _ in range(60):
            d = P(w) / dP(w)
            w -= d
            if abs(d) < mp.mpf(10) ** (-mp.mp.dps + 5):
                break
        out.append(w)
    return out, P, dP


def pairs(h, mu):
    """returns w_1..w_{h-1}: one of each pair {w,1/w} (the one with |w|>=1), and diagnostic info"""
    rts, P, dP = roots_P(h, mu)
    # remove root -1
    i0 = min(range(len(rts)), key=lambda i: abs(rts[i] + 1))
    dm1 = abs(rts[i0] + 1)
    rest = [w for i, w in enumerate(rts) if i != i0]
    minsep = min([abs(a - b) for i, a in enumerate(rts) for b in rts[i + 1:]]) if len(rts) > 1 else mp.inf
    resid = max(abs(P(w)) for w in rts)
    used = [False] * len(rest)
    ws = []
    pairerr = mp.mpf(0)
    for i, w in enumerate(rest):
        if used[i]: continue
        used[i] = True
        j = min((j for j in range(len(rest)) if not used[j]), key=lambda j: abs(rest[j] - 1 / w))
        used[j] = True
        pairerr = max(pairerr, abs(rest[j] - 1 / w))
        ws.append(w if abs(w) >= abs(rest[j]) else rest[j])
    return ws, dict(dm1=dm1, minsep=minsep, resid=resid, pairerr=pairerr,
                    mincirc=min([abs(abs(w) - 1) for w in rest]) if rest else mp.inf,
                    mindP=min(abs(dP(w)) for w in rts))


def rhs71(q, r, mu, ws):
    h = (q + 1) // 2
    pi = (-1) ** (r + 1)
    k = (r + 1) // 2
    vs = [mp.sqrt(w) for w in ws]
    num = mp.matrix([[v ** (r + 2 * a) + pi * v ** (-(r + 2 * a)) for a in range(1, h)] for v in vs])
    b = [(2 * a - 1) if r % 2 == 1 else 2 * a for a in range(1, h)]
    den = mp.matrix([[v ** ba + pi * v ** (-ba) for ba in b] for v in vs])
    dd = mp.det(den) if h > 1 else mp.mpf(1)
    nn = mp.det(num) if h > 1 else mp.mpf(1)
    return abs(mu) ** k * abs(nn) / abs(dd), dd


def test71():
    mus = [mp.mpc(0, 1), mp.mpc(0, -1), mp.mpc(2), mp.mpc('0.5'), mp.mpc(-3), mp.mpc('0.3', '0.7'), mp.mpc('-1.7', '2.2'),
           mp.mpc('0.01', '-0.02'), mp.mpc(5, 5), mp.mpc('0.9', '0.1')]
    tot = bad_in = 0
    first_ok = {}
    for q in (3, 5, 7, 9, 11, 13):
        h = (q + 1) // 2
        for mu in mus:
            ws, info = pairs(h, mu)
            Vok = info['minsep'] > mp.mpf(10) ** -20
            # (7.1) and Delta formulas
            vs = [mp.sqrt(w) for w in ws]
            zs = [w + 1 / w for w in ws]
            Dp = mp.det(mp.matrix([[v ** (2 * a - 1) + v ** (-(2 * a - 1)) for a in range(1, h)] for v in vs]))
            Dm = mp.det(mp.matrix([[v ** (2 * a) - v ** (-(2 * a)) for a in range(1, h)] for v in vs]))
            vdm = mp.mpf(1)
            for i in range(len(zs)):
                for j in range(i + 1, len(zs)):
                    vdm *= (zs[j] - zs[i])
            e1 = abs(Dp - mp.fprod([v + 1 / v for v in vs]) * vdm) / abs(Dp)
            e2 = abs(Dm - mp.fprod([v * v - 1 / (v * v) for v in vs]) * vdm) / abs(Dm)
            e3 = abs(abs(Dm / Dp) ** 2 - abs(1 + mu) / abs(mu))
            if max(e1, e2, e3) > mp.mpf(10) ** -30:
                print("FAIL Delta/(7.1) q=%d mu=%s" % (q, mu), e1, e2, e3)
                bad_in += 1
            rows = []
            for r in list(range(1, q + 8)) + [q + 20, q + 21, 60, 61]:
                lhs = abs(chi_num(q, r, mu))
                rhs, dd = rhs71(q, r, mu, ws)
                rel = abs(lhs - rhs) / max(abs(lhs), mp.mpf(10) ** -40)
                good = rel < mp.mpf(10) ** -25
                rows.append((r, good))
                if r >= q + 3:
                    tot += 1
                    if not good:
                        bad_in += 1
                        print("FAIL 7.1 q=%d r=%d mu=%s rel=%s" % (q, r, mu, mp.nstr(rel, 5)))
            okr = [r for r, g in rows if g]
            badr = [r for r, g in rows if not g]
            print("q=%d mu=%s (V)ok=%s: formula fails for r in %s ; holds for all other tested r (min holding r=%d)" % (
                q, mp.nstr(mu, 4), Vok, badr, min(okr)), flush=True)
    print("Lemma 7.1: tests with r>=q+3: %d, failures %d" % (tot, bad_in))


def test72(hmax=60):
    bad = 0
    for h in range(2, hmax + 1):
        # exact squarefreeness: N = A^2+B^2, A = w^(h-1)+w^h, B = 1+w^(2h-1); gcd(N,N') must be w+1
        A = [0] * (2 * h); A[h - 1] = 1; A[h] = 1
        B = [0] * (2 * h); B[0] = 1; B[2 * h - 1] = 1
        A = fmpz_poly(A); B = fmpz_poly(B)
        N = A * A + B * B
        g = N.gcd(N.derivative())
        exact_ok = (g == fmpz_poly([1, 1]) or g == -fmpz_poly([1, 1]))
        ws, info = pairs(h, mp.mpc(0, 1))
        num_ok = (len(ws) == h - 1 and info['dm1'] < mp.mpf(10) ** -40 and info['mincirc'] > mp.mpf(10) ** -6
                  and info['minsep'] > mp.mpf(10) ** -6 and info['pairerr'] < mp.mpf(10) ** -30
                  and info['resid'] < mp.mpf(10) ** -30 and all(abs(w) > 1 for w in ws))
        if not (exact_ok and num_ok):
            bad += 1
            print("FAIL 7.2 h=%d" % h, exact_ok, info)
        if h in (2, 3, 4, 5, 10, 20, 40, 60):
            print("h=%d exact squarefree:%s  min||w|-1|=%s  minsep=%s  min|P'|=%s" % (
                h, exact_ok, mp.nstr(info['mincirc'], 6), mp.nstr(info['minsep'], 6), mp.nstr(info['mindP'], 6)))
    print("Lemma 7.2: h=2..%d, failures %d" % (hmax, bad))


def testB(qs, rmax):
    for q in qs:
        h = (q + 1) // 2
        ws, info = pairs(h, mp.mpc(0, 1))
        rho = mp.fprod([abs(w) ** 2 for w in ws])
        s = {r: s_exact(q, r) for r in range(rmax - 6, rmax + 1)}
        # exact s against Lemma 7.1 at mu=i
        e71 = 0
        for r in range(max(q + 3, rmax - 6), rmax + 1):
            rhs, _ = rhs71(q, r, mp.mpc(0, 1), ws)
            e71 = max(e71, abs(rhs ** 2 / s[r] - 1))
        out = []
        for r in (rmax - 2, rmax - 1):
            rat = mp.mpf(s[r + 1]) / s[r - 1]
            cr = mp.mpf(s[r]) ** 2 / (mp.mpf(s[r - 1]) * s[r + 1])
            n = r - h + 1
            target = 2 if (n + h) % 2 == 0 else mp.mpf(1) / 2
            out.append("n=%d(n+h %s): s_n^2/(s_{n-1}s_{n+1})=%s target %s; s_{n+1}/s_{n-1}=%s" % (
                n, "even" if (n + h) % 2 == 0 else "odd", mp.nstr(cr, 15), mp.nstr(target, 3), mp.nstr(rat, 15)))
        # leading constant
        r = rmax
        pi = (-1) ** (r + 1)
        vs = [mp.sqrt(w) for w in ws]
        V = mp.det(mp.matrix([[w ** a for a in range(1, h)] for w in ws]))
        if pi == 1:
            D = mp.det(mp.matrix([[v ** (2 * a - 1) + v ** (-(2 * a - 1)) for a in range(1, h)] for v in vs]))
        else:
            D = mp.det(mp.matrix([[v ** (2 * a) - v ** (-(2 * a)) for a in range(1, h)] for v in vs]))
        asym = rho ** (mp.mpf(r) / 2) * abs(V) ** 2 / abs(D) ** 2
        print("q=%d rho=%s min|w_j|=%s  7.1-vs-exact max rel err=%s  s_r/asymptotic(r=%d)-1=%s" % (
            q, mp.nstr(rho, 12), mp.nstr(min(abs(w) for w in ws), 8), mp.nstr(e71, 3), r, mp.nstr(mp.mpf(s[r]) / asym - 1, 3)))
        for o in out:
            print("   " + o)
        sys.stdout.flush()


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "71": test71()
    if what == "72": test72(int(sys.argv[2]) if len(sys.argv) > 2 else 60)
    if what == "B": testB([3, 5, 7, 9, 11, 13, 15], int(sys.argv[2]) if len(sys.argv) > 2 else 400)
