# Local statements: kernel E of M over A_k = K[x]/(x^k), mu = mu0 + x; T by forward continuation, R; tests of
# Lemma 3.1'/(3.1)/(3.2), Lemma 4.2, Lemma 5.1 (conclusion), the eigenvalue -1 statement and (6.1).
# K = F_p (mod = p) or K = Q via integer arithmetic (mod = 0, mu0 integer).
import sys
from common import *
from flint import fmpz_mat, nmod_mat, nmod_poly, fmpz_poly


class LA:
    def __init__(self, mod):
        self.mod = mod

    def mat(self, cols, nrows):
        """matrix with given column vectors"""
        nc = len(cols)
        ent = [cols[j][i] for i in range(nrows) for j in range(nc)]
        if self.mod:
            return nmod_mat(nrows, nc, [e % self.mod for e in ent], self.mod)
        return fmpz_mat(nrows, nc, ent)

    def rank(self, cols, nrows):
        if not cols:
            return 0
        return self.mat(cols, nrows).rank()

    def null(self, cols, nrows):
        """coordinate vectors c with sum c_j cols_j = 0"""
        if not cols:
            return []
        A = self.mat(cols, nrows)
        X, nul = A.nullspace()
        T = X.tolist()
        return [[int(T[i][j]) for i in range(len(cols))] for j in range(nul)]

    def red(self, v):
        if self.mod:
            return [a % self.mod for a in v]
        return v


def ord_at(poly, mu0, mod):
    """order of vanishing of fmpz_poly at mu0 over F_p or Q"""
    if mod:
        f = nmod_poly([int(c) % mod for c in poly.coeffs()], mod)
        lin = nmod_poly([(-mu0) % mod, 1], mod)
        if f == 0: return 10**9
        o = 0
        while True:
            qq, rr = divmod(f, lin)
            if rr != 0: return o
            f = qq; o += 1
    f = poly
    lin = fmpz_poly([-mu0, 1])
    o = 0
    while True:
        qq, rr = divmod(f, lin)
        if rr != 0: return o
        f = qq; o += 1


def local_test(q, n, mu0, mod, Dp, Dm, ch, verbose=True):
    h = (q + 1) // 2
    r = n + h - 1
    pi = (-1) ** (r + 1)
    la = LA(mod)
    oP, oM = ord_at(Dp, mu0, mod), ord_at(Dm, mu0, mod)
    k = oP + oM
    if k == 0:
        return None
    k += 1  # one more than needed, to see that the kernel has stabilised
    ochi = ord_at(ch, mu0, mod)
    ochim = ord_at(ch, -mu0, mod)
    P, Q = PQ(q, n)
    Psm = [sm(q, c) for c in P]
    Qsm = [sm(q, c) for c in Q]
    pidx = {c: i for i, c in enumerate(Psm)}
    nP = len(P)
    dimv = nP * k
    Pf = set(range(-(r - 1), r, 2))

    def mulmu(a):
        out = [mu0 * a[0]] + [mu0 * a[j] + a[j - 1] for j in range(1, k)]
        return out

    # M over A_k as columns
    rows = len(Q) * k
    cols = [[0] * rows for _ in range(dimv)]
    for qi, (s, m) in enumerate(Qsm):
        for (c, vert) in (((s + 1, m + 1), 0), ((s - 1, m - 1), 0), ((s + 1, m - q), 1), ((s - 1, m + q), 1)):
            if c in pidx:
                pc = pidx[c]
                for j in range(k):
                    e = [0] * k; e[j] = 1
                    img = mulmu(e) if vert else e
                    for jj in range(k):
                        if img[jj]:
                            cols[pc * k + j][qi * k + jj] += img[jj]
    nulls = la.null(cols, rows)
    d = len(nulls)
    res = {"ordD+": oP, "ordD-": oM, "dimE": d, "ordchi": ochi, "ordchi(-)": ochim}
    ok = True
    fails = []

    def chk(name, cond):
        nonlocal ok
        if not cond:
            ok = False; fails.append(name)

    chk("dimE=ordD", d == oP + oM)

    def todict(v):
        return {c: v[i * k:(i + 1) * k] for i, c in enumerate(Psm)}

    def tovec(phi):
        v = []
        for c in Psm:
            v += phi[c]
        return la.red(v)

    def Mapply(v):
        out = [0] * rows
        A = la.mat(cols, rows)
        return A

    def inE(v):
        # M v == 0
        phi = todict(v)
        for (s, m) in Qsm:
            acc = [0] * k
            for (c, vert) in (((s + 1, m + 1), 0), ((s - 1, m - 1), 0), ((s + 1, m - q), 1), ((s - 1, m + q), 1)):
                if c in phi:
                    t = mulmu(phi[c]) if vert else phi[c]
                    acc = [a + b for a, b in zip(acc, t)]
            if any(la.red(acc)):
                return False
        return True

    upper_ok = True

    def Tapply(v):
        nonlocal upper_ok
        phi = dict(todict(v))
        zero = [0] * k
        s = n + 1
        while s + 1 <= n + 2 * h:
            # P cells of layer s+1 by increasing m
            layer = sorted(m for m in Pf if (m - (s + 1) - h) % (2 * h) == 0)
            for mp in layer:
                m = mp - 1  # Q cell (s, m)
                a = phi.get((s - 1, m - 1), zero)
                b = mulmu(phi.get((s - 1, m + q), zero)) if (m + q) in Pf else zero
                c = mulmu(phi.get((s + 1, m + 1 - 2 * h), zero)) if (m - q) in Pf else zero
                phi[(s + 1, mp)] = la.red([-(x + y + z) for x, y, z in zip(a, b, c)])
            # upper boundary cell (s, r) if it exists: check lambda_s = 0 (Lemma 3.3)
            if (r - s - h) % (2 * h) == 0:
                a = phi.get((s - 1, r - 1), zero)
                b = mulmu(phi.get((s + 1, r - q), zero)) if (r - q) in Pf else zero
                if any(la.red([x + y for x, y in zip(a, b)])):
                    upper_ok = False
            s += 2
        out = {c: phi[(c[0] + 2 * h, c[1])] for c in Psm}
        return tovec(out)

    def Rapply(v):
        phi = todict(v)
        return tovec({c: phi[(-c[0], -c[1])] for c in Psm})

    def comb(coef, vecs):
        out = [0] * dimv
        for cf, w in zip(coef, vecs):
            if cf:
                out = [a + cf * b for a, b in zip(out, w)]
        return la.red(out)

    def add(u, w, cu=1, cw=1):
        return la.red([cu * a + cw * b for a, b in zip(u, w)])

    Ecoords = nulls
    basis = [la.red(c) for c in Ecoords]  # the null vectors are themselves the phi vectors
    TB = [Tapply(b) for b in basis]
    RB = [Rapply(b) for b in basis]
    chk("T maps E to E", all(inE(w) for w in TB))
    chk("R maps E to E", all(inE(w) for w in RB))
    chk("upper boundary eqs hold in continuation (L3.3)", upper_ok)
    # R T R T = 1
    chk("RTRT=1", all(Rapply(Tapply(Rapply(tb))) == b for tb, b in zip(TB, basis)))
    # dim E^+-
    dEp = la.rank([add(rb, b) for rb, b in zip(RB, basis)], dimv)
    dEm = la.rank([add(rb, b, 1, -1) for rb, b in zip(RB, basis)], dimv)
    res["dimE+"] = dEp; res["dimE-"] = dEm
    chk("dimE+-=ordD+-", dEp == oP and dEm == oM)
    # Lemma 4.2
    Tm1 = [add(tb, b, 1, -1) for tb, b in zip(TB, basis)]
    Rmpi = [add(rb, b, 1, -pi) for rb, b in zip(RB, basis)]
    r1 = la.rank(Tm1, dimv)
    r2 = la.rank(Tm1 + Rmpi, dimv)
    chk("Lemma 4.2: (R-pi)E in (T-1)E", r1 == r2)
    # control: is (R+pi)E in (T-1)E?  (would make the purity statement vacuous)
    Rppi = [add(rb, b, 1, pi) for rb, b in zip(RB, basis)]
    res["ctrl(R+pi)in(T-1)"] = (la.rank(Tm1 + Rppi, dimv) == r1)
    # ker(T-1)
    Kc = la.null(Tm1, dimv)
    Kb = [comb(c, basis) for c in Kc]
    dK = len(Kb)
    dKpi = la.rank([add(Rapply(w), w, 1, pi) for w in Kb], dimv)
    res["dimker(T-1)"] = dK; res["dimker(T-1)^pi"] = dKpi
    chk("dim ker(T-1)^pi = ord chi", dKpi == ochi)
    # (3.1): dim ker(T-1) = dim ker_{A_k} B
    Qf, Pfl, B = Bmat(q, r)
    bc = [[0] * (len(Qf) * k) for _ in range(len(Pfl) * k)]
    for (a, b), (c0, c1) in B.items():
        ia, ib = Qf.index(a), Pfl.index(b)
        for j in range(k):
            bc[ib * k + j][ia * k + j] += c0 + c1 * mu0
            if j + 1 < k:
                bc[ib * k + j][ia * k + j + 1] += c1
    dkB = len(la.null(bc, len(Qf) * k))
    res["dimkerB"] = dkB
    chk("(3.1) dim ker(T-1) = dim ker_A B", dkB == dK)

    def geneig(eps):
        # generalized eigenspace of T for eigenvalue eps: kernel of (T-eps)^d on E
        cur = basis
        for _ in range(d):
            cur = [add(Tapply(w), w, 1, -eps) for w in cur]
            if not any(any(w) for w in cur):
                break
        cs = la.null(cur, dimv)
        return [comb(c, basis) for c in cs]

    V1 = geneig(1)
    tr1 = la.rank([add(Rapply(w), w) for w in V1], dimv) - la.rank([add(Rapply(w), w, 1, -1) for w in V1], dimv)
    res["dimV1"] = len(V1); res["tr(R|V1)"] = tr1
    chk("Lemma 5.1: tr(R|V1) = pi*dim ker(T-1)^pi", tr1 == pi * dKpi)
    chk("tr(R|V1) = pi*ord chi", tr1 == pi * ochi)
    Vm = geneig(-1)
    trm = la.rank([add(Rapply(w), w) for w in Vm], dimv) - la.rank([add(Rapply(w), w, 1, -1) for w in Vm], dimv)
    res["dimV-1"] = len(Vm); res["tr(R|V-1)"] = trm
    chk("tr(R|V_-1) = -pi*ord_{-mu0} chi", trm == -pi * ochim)
    chk("(6.1)", oP - oM == pi * (ochi - ochim))
    chk("ordD_pi >= ord chi", (oP if pi == 1 else oM) >= ochi)
    res["ok"] = ok; res["fails"] = fails
    if verbose or not ok:
        print("q=%d n=%d mu0=%d mod=%d k=%d pi=%+d %s" % (q, n, mu0, mod, k, pi, res), flush=True)
    return res


def polys(q, n):
    h = (q + 1) // 2
    bl = sym_blocks(q, n)
    return interp_det(*bl[1]), interp_det(*bl[-1]), chi(q, n + h - 1)


if __name__ == "__main__":
    mode = sys.argv[1]
    tot = bad = 0
    stats = {"both": 0, "chi": 0, "mult>1": 0, "V-1": 0, "nonsemisimple": 0}

    def account(res):
        global tot, bad
        if res is None: return
        tot += 1
        if not res["ok"]: bad += 1
        if res["ordchi"] and res["ordchi(-)"]: stats["both"] += 1
        if res["ordchi"]: stats["chi"] += 1
        if res["dimE"] > 1: stats["mult>1"] += 1
        if res["dimV-1"]: stats["V-1"] += 1
        if res["dimV1"] > res["dimker(T-1)"]: stats["nonsemisimple"] += 1

    if mode == "char0":
        # all (q,n) where D(+-1)=0, over Q
        for q, nmax in ((1, 6), (3, 14), (5, 16), (7, 16), (9, 16), (11, 16)):
            for n in range(1, nmax + 1):
                Dp, Dm, ch = polys(q, n)
                for mu0 in (1, -1):
                    if (ord_at(Dp, mu0, 0) + ord_at(Dm, mu0, 0)) * len(cells(q, n)) // 2 > 1500:
                        print("skip (too big) q=%d n=%d mu0=%d" % (q, n, mu0)); continue
                    account(local_test(q, n, mu0, 0, Dp, Dm, ch))
    else:
        primes = [int(x) for x in sys.argv[2].split(",")]
        qs = [int(x) for x in sys.argv[3].split(",")]
        nmax = int(sys.argv[4])
        for q in qs:
            for n in range(1, nmax + 1):
                Dp, Dm, ch = polys(q, n)
                for p in primes:
                    f = nmod_poly([int(c) % p for c in (Dp * Dm).coeffs()], p)
                    roots = [t for t in range(1, p) if int(f(t)) == 0] if p < 2000 else \
                        sorted(set(int(-g[0]) % p for g, e in f.factor()[1] if g.degree() == 1))
                    for mu0 in roots:
                        if (ord_at(Dp, mu0, p) + ord_at(Dm, mu0, p) + 1) * len(cells(q, n)) // 2 > 2500:
                            continue
                        account(local_test(q, n, mu0, p, Dp, Dm, ch, verbose=False))
    print("mode=%s cases=%d failures=%d stats=%s" % (mode, tot, bad, stats))
