"""Direct tests of Lemma 3.1/3.3 (over Z[mu]) and Lemma 3.3/4.1/4.2/5.1/5.2 + 'Ordnungen'
over A = F_p[x]/((x-mu0)^k) at roots mu0 of D mod p (exact linear algebra)."""
import sys
from rlib import *
from flint import nmod_poly, nmod_mat, fmpz_poly


class Ctx:
    """strip geometry in (s,m) coordinates + ring ops (only +,- and multiplication by mu needed)"""
    def __init__(self, q, n, mulmu, zero):
        self.q, self.n, self.h = q, n, (q + 1) // 2
        self.fp, self.fq = set(frakP(q, n)), set(frakQ(q, n))
        self.mulmu, self.zero = mulmu, zero
        self.N = n + self.h - 1

    def Players(self, s):   # m-values of P_s
        assert (s - self.n) % 2 == 0
        return sorted(m for m in self.fp if (m - s - self.h) % (2 * self.h) == 0)

    def Qlayer(self, s):
        assert (s - self.n) % 2 == 1
        return sorted(m for m in self.fq if (m - s - self.h) % (2 * self.h) == 0)

    def star(self, phi, s, m):
        g = lambda c: phi.get(c, self.zero) if c[1] in self.fp else self.zero
        q = self.q
        return g((s + 1, m + 1)) + g((s - 1, m - 1)) + self.mulmu(g((s + 1, m - q)) + g((s - 1, m + q)))

    def extend(self, phi, s_from, s_to):
        """phi given on P_{s_from}; fills P layers up to s_to using (*) at non-upper Q cells (Lemma 3.1)."""
        phi = dict(phi)
        q = self.q
        z = self.zero
        for s in range(s_from + 1, s_to, 2):
            got = set()
            for m in self.Qlayer(s):
                if m == self.N:
                    continue
                g = lambda c: phi.get(c, z) if c[1] in self.fp else z
                assert (s + 1, m + 1) not in phi
                phi[(s + 1, m + 1)] = z - g((s - 1, m - 1)) - self.mulmu(g((s - 1, m + q)) + g((s + 1, m - q)))
                got.add(m + 1)
            assert sorted(got) == self.Players(s + 1), 'Lemma 3.1 bijection fails'
        return phi

    def lam(self, phi, s):
        assert (s - (self.n - 1)) % (2 * self.h) == 0
        return phi[(s - 1, self.N - 1)] + self.mulmu(phi[(s + 1, self.n - self.h)])


def test_Zmu(q, n):
    """A = Z[mu]: T on U, lambda functionals, det L = +-D, row-span consequence of Cayley-Hamilton."""
    h = (q + 1) // 2
    C = Ctx(q, n, lambda v: v * X, ZERO)
    K = (n - 1) // h + 1
    s0 = n - 1 - 2 * h * (K - 1)
    base = C.Players(-n)
    assert len(base) == K
    extra = 3
    send = s0 + 2 * h * (K + extra) + 3
    ext = []
    for m0 in base:
        phi = {(-n, m): (ONE if m == m0 else ZERO) for m in base}
        ext.append(C.extend(phi, -n, send))
    assert C.Players(-n + 2 * h) == base
    # T matrix: column c = coordinates of T e_c
    T = [[ext[c][(-n + 2 * h, m)] for c in range(K)] for m in base]
    # L rows: lambda_{s0+2hj}
    L = [[C.lam(ext[c], s0 + 2 * h * j) for c in range(K)] for j in range(K + extra)]
    # lambda_s o T = lambda_{s+2h}:  L[j+1] = L[j] * T
    ok_shift = all(
        L[j + 1][c] == sum((L[j][r] * T[r][c] for r in range(K)), ZERO)
        for j in range(K + extra - 1) for c in range(K))
    cells, P, Q = pq_cells(q, n)
    D = det_bareiss(M_matrix(P, Q))
    dL = det_bareiss([row[:] for row in L[:K]])
    ok_det = pm_equal(dL, D)
    # rows K.. are Z[mu]-combinations of rows 0..K-1 (Cramer, exact division)
    ok_span = True
    for j in range(K, K + extra):
        for i in range(K):
            Li = [row[:] for row in L[:K]]
            Li[i] = L[j][:]
            num = det_bareiss(Li)
            if dL == ZERO or divmod(num, dL)[1] != ZERO:
                ok_span = False
    # Cayley-Hamilton itself: charpoly via Faddeev-LeVerrier is overkill; test T^K in span{T^0..T^{K-1}} skipped
    return ok_shift, ok_det, ok_span, dL.degree()


def rref_rows(vecs, p):
    """vecs: list of lists mod p. returns (rref rows, pivots)."""
    if not vecs:
        return [], []
    Mx = nmod_mat(len(vecs), len(vecs[0]), [int(v) for row in vecs for v in row], p)
    R, rank = Mx.rref()
    rows, piv = [], []
    for i in range(rank):
        row = [int(R[i, j]) for j in range(R.ncols())]
        piv.append(next(j for j, v in enumerate(row) if v))
        rows.append(row)
    return rows, piv


def nullspace(rows, ncols, p):
    if not rows:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    Mx = nmod_mat(len(rows), ncols, [int(v) % p for row in rows for v in row], p)
    Xn, nullity = Mx.nullspace()
    return [[int(Xn[i, j]) for i in range(ncols)] for j in range(nullity)]


def rank(rows, ncols, p):
    if not rows:
        return 0
    return nmod_mat(len(rows), ncols, [int(v) % p for row in rows for v in row], p).rank()


def test_modp(q, n, p, mu0, k, D, Dp, Dm, minors, report):
    h = (q + 1) // 2
    xp = nmod_poly([0, 1], p)
    MOD = nmod_poly([(-mu0) % p, 1], p) ** k
    zero = nmod_poly([0], p)
    one = nmod_poly([1], p)
    mulmu = lambda v: (v * xp) % MOD
    C = Ctx(q, n, mulmu, zero)
    cells, P, Q = pq_cells(q, n)
    Psm = [sm(*c, q) for c in P]
    Qsm = [sm(*c, q) for c in Q]
    nP = len(P)
    # companion of mu on A in basis x^j
    comp = [[0] * k for _ in range(k)]
    for j in range(k):
        cj = [int(c) for c in ((xp ** (j + 1)) % MOD).coeffs()]
        for i, c in enumerate(cj):
            comp[i][j] = c
    ent = M_entries(P, Q)
    rows = [[0] * (nP * k) for _ in range(len(Q) * k)]
    for (qi, pi), kind in ent.items():
        for i in range(k):
            for j in range(k):
                v = (1 if i == j else 0) if kind == 'h' else comp[i][j]
                rows[qi * k + i][pi * k + j] = v
    basis = nullspace(rows, nP * k, p)
    dimE = len(basis)

    def ordat(poly, a):
        f = nmod_poly([int(c) % p for c in poly.coeffs()], p)
        lin = nmod_poly([(-a) % p, 1], p)
        e = 0
        while f.degree() >= 0 and divmod(f, lin)[1] == zero:
            f = divmod(f, lin)[0]; e += 1
        return e

    oD, oDp, oDm = ordat(D, mu0), ordat(Dp, mu0), ordat(Dm, mu0)
    res = {}
    res['5.1a dimE=ordD'] = (dimE == oD) if k >= oD else None

    def tofun(vec):
        return {Psm[i]: nmod_poly([vec[i * k + j] for j in range(k)], p) for i in range(nP)}

    def tovec(phi):
        out = []
        for c in Psm:
            cs = [int(x) for x in phi[c].coeffs()]
            out.extend(cs + [0] * (k - len(cs)))
        return out

    K = (n - 1) // h + 1
    s0 = n - 1 - 2 * h * (K - 1)
    periods = K + 4
    send = n + 2 * h * periods + 3

    def plus(phi):   # phi on P (|s|<=n) -> extension to s >= -n
        start = {c: v for c, v in phi.items() if c[0] == -n}
        return C.extend(start, -n, send)

    def Rf(phi):
        return {(-s, -m): v for (s, m), v in phi.items()}

    def Tplus(phi):
        e = plus(phi)
        return {c: e[(c[0] + 2 * h, c[1])] for c in Psm}

    def Tminus(phi):
        return Rf(Tplus(Rf(phi)))

    ok33 = ok41a = ok41b = ok41c = okE = True
    Tvecs, Rvecs = [], []
    for vec in basis:
        phi = tofun(vec)
        e = plus(phi)
        # Lemma 3.3: extension agrees on the pillow and satisfies (*) at ALL Q cells with s>-n
        if any(e[c] != phi[c] for c in Psm): ok33 = False
        for s in range(-n + 1, send - 2, 2):
            for m in C.Qlayer(s):
                if C.star(e, s, m) != zero: ok33 = False
        tp = Tplus(phi)
        tm = Tminus(phi)
        # T+ phi in E ?
        for (s, m) in Qsm:
            if C.star(tp, s, m) != zero or C.star(tm, s, m) != zero: okE = False
        if Tminus(tp) != phi: ok41a = False
        if Tplus(tm) != phi: ok41b = False
        if Rf(Tplus(Rf(phi))) != tm: ok41c = False   # tautological by construction; kept for form
        # independent check of T- : backward extension done directly through R of extension
        Tvecs.append(tovec(tp))
        Rvecs.append(tovec(Rf(phi)))
    res['3.3 extension'] = ok33
    res['T+-phi in E'] = okE
    res['4.1 T-T+=id'] = ok41a
    res['4.1 T+T-=id'] = ok41b

    if dimE:
        rr, piv = rref_rows(basis, p)
        # coordinates w.r.t. rref basis
        def coords(v):
            return [v[j] for j in piv]
        def inspan(v):
            c = coords(v)
            w = [sum(c[i] * rr[i][j] for i in range(dimE)) % p for j in range(len(v))]
            return w == [x % p for x in v]
        Tm = []; Rm = []
        for row in rr:
            phi = tofun(row)
            tv = tovec(Tplus(phi)); rv = tovec(Rf(phi))
            assert inspan(tv) and inspan(rv)
            Tm.append(coords(tv)); Rm.append(coords(rv))   # row i = image of basis i
        I = [[1 if i == j else 0 for j in range(dimE)] for i in range(dimE)]
        add = lambda A_, B_, c: [[(A_[i][j] + c * B_[i][j]) % p for j in range(dimE)] for i in range(dimE)]
        mul = lambda A_, B_: [[sum(A_[i][l] * B_[l][j] for l in range(dimE)) % p for j in range(dimE)] for i in range(dimE)]
        res['RTRT=id'] = mul(mul(Rm, Tm), mul(Rm, Tm)) == I
        res['R^2=id'] = mul(Rm, Rm) == I
        dEp = dimE - rank(add(Rm, I, -1), dimE, p)
        dEm = dimE - rank(add(Rm, I, 1), dimE, p)
        res['dimE+-=ordD+-'] = ((dEp, dEm) == (oDp, oDm)) if k >= oD else None
        kers = {}
        for eps in (1, -1):
            # left null vectors c with c*(Tm - eps I) = 0  (rows are images)
            A_ = add(Tm, I, -eps)
            At = [[A_[j][i] for j in range(dimE)] for i in range(dimE)]
            ker = nullspace(At, dimE, p)
            kers[eps] = len(ker)
            # Lemma 4.2: Gamma
            fpl = sorted(C.fp)
            Bm = B_matrix(q, n)
            okG = True
            gam_vecs = []
            for c in ker:
                v = [sum(c[i] * rr[i][j] for i in range(dimE)) % p for j in range(nP * k)]
                phi = tofun(v)
                e = plus(phi)
                Gam = {}
                for (s, m), val in e.items():
                    y = (s - m + h) // (2 * h)
                    g = val if (eps == 1 or y % 2 == 0) else zero - val
                    if m in Gam and Gam[m] != g: okG = False     # well-definedness
                    Gam[m] = g
                if set(Gam) != C.fp: okG = False
                # B(eps*mu) Gamma = 0
                for m in sorted(C.fq):
                    gg = lambda t: Gam.get(t, zero)
                    val = gg(m + 1) + gg(m - 1)
                    w = mulmu(gg(m - q) + gg(m + q))
                    val = val + (w if eps == 1 else zero - w)
                    if val != zero: okG = False
                gv = []
                for m in fpl:
                    cs = [int(x) for x in Gam[m].coeffs()]
                    gv.extend(cs + [0] * (k - len(cs)))
                gam_vecs.append(gv)
            if ker and rank(gam_vecs, len(gam_vecs[0]), p) != len(ker): okG = False   # injectivity
            res[f'4.2 eps={eps}'] = okG
        res['5.2 ineq'] = abs(dEp - dEm) <= kers[1] + kers[-1]
        # Lemma 5.1(b) over F_p: dim ker_A B(eps mu) <= ord of gcd of minors mod p at eps*mu0... (g_p(eps mu) at mu0)
        gp = nmod_poly([0], p)
        for mn in minors:
            gp = gp.gcd(nmod_poly([int(c) % p for c in mn.coeffs()], p))
        for eps in (1, -1):
            fpl = sorted(C.fp); fql = sorted(C.fq)
            ci = {m: i for i, m in enumerate(fpl)}
            rowsB = [[0] * (len(fpl) * k) for _ in range(len(fql) * k)]
            for r, m in enumerate(fql):
                for d, kind in ((1, 'h'), (-1, 'h'), (q, 'v'), (-q, 'v')):
                    if m + d in ci:
                        for i in range(k):
                            for j in range(k):
                                v = (1 if i == j else 0) if kind == 'h' else eps * comp[i][j]
                                rowsB[r * k + i][ci[m + d] * k + j] = (rowsB[r * k + i][ci[m + d] * k + j] + v) % p
            dkB = len(fpl) * k - rank(rowsB, len(fpl) * k, p)
            # ord at mu0 of g_p(eps*mu)  = ord at eps*mu0 of g_p
            f = gp; e_ = 0
            lin = nmod_poly([(-eps * mu0) % p, 1], p)
            while divmod(f, lin)[1] == zero:
                f = divmod(f, lin)[0]; e_ += 1
            res[f'5.1b eps={eps}'] = dkB <= e_
            res[f'kerT-{eps} <= kerB'] = kers[eps] <= dkB
        info = f"dimE={dimE} ordD={oD} E+={dEp} E-={dEm} ker(T-1)={kers[1]} ker(T+1)={kers[-1]}"
    else:
        info = f"dimE=0 ordD={oD}"
    bad = [key for key, v in res.items() if v is False]
    report.append((q, n, p, mu0, k, info, bad))
    return bad


if __name__ == '__main__':
    print('--- A = Z[mu] ---')
    for q in (1, 3, 5, 7):
        for n in range(1, {1: 6, 3: 9, 5: 10, 7: 10}[q] + 1):
            r = test_Zmu(q, n)
            print(f"q={q} n={n}: lambda_s o T=lambda_(s+2h):{r[0]}  det L=+-D:{r[1]}  rows j>=K in span:{r[2]}", flush=True)
    print('--- A = F_p[x]/((x-mu0)^k) ---')
    total = 0; badall = []
    for q in (1, 3, 5, 7):
        for n in range(1, {1: 6, 3: 8, 5: 9, 7: 9}[q] + 1):
            cells, P, Q = pq_cells(q, n)
            D = det_bareiss(M_matrix(P, Q))
            Dp = det_bareiss(M_pm(P, Q, 1)); Dm = det_bareiss(M_pm(P, Q, -1))
            g, minors = g_poly(q, n)
            cnt = 0
            for p in (3, 5, 7, 11, 13, 17, 29, 41, 101):
                f = nmod_poly([int(c) % p for c in D.coeffs()], p)
                for mu0 in range(p):
                    if int(f(mu0)) != 0:
                        continue
                    e = 0; ff = f; lin = nmod_poly([(-mu0) % p, 1], p)
                    while divmod(ff, lin)[1] == nmod_poly([0], p):
                        ff = divmod(ff, lin)[0]; e += 1
                    for k in sorted({1, e, e + 1}):
                        if k * len(P) > 400:
                            continue
                        rep = []
                        bad = test_modp(q, n, p, mu0, k, D, Dp, Dm, minors, rep)
                        total += 1; cnt += 1
                        if bad or (cnt <= 2):
                            print(rep[0], flush=True)
                        if bad: badall.append(rep[0])
            print(f"q={q} n={n}: {cnt} (p,mu0,k) cases", flush=True)
    print('total cases', total, 'FAILURES', badall)
