# Independent referee code, written from the definitions in q-Kissen-Beweis.md / q-Kissen-Hanusa-exakt.md.
from flint import fmpz_mat, fmpz_poly, fmpq_poly, fmpq, fmpz
from functools import lru_cache


def cells(q, n):
    out = []
    j = 0
    while True:
        lo, hi = -n + q * j, n - 1 - j
        if lo > hi:
            break
        out += [(x, 1 + j) for x in range(lo, hi + 1)]
        j += 1
    j = 0
    while True:
        lo, hi = -n + j, n - 1 - q * j
        if lo > hi:
            break
        out += [(x, -j) for x in range(lo, hi + 1)]
        j += 1
    return out


def sm(q, c):
    h = (q + 1) // 2
    x, y = c
    return (x + y, x - q * y + h)


def rot(c):
    return (-1 - c[0], 1 - c[1])


def PQ(q, n):
    cs = cells(q, n)
    P = sorted(c for c in cs if (c[0] + c[1] - n) % 2 == 0)
    Q = sorted(c for c in cs if (c[0] + c[1] - n) % 2 != 0)
    return P, Q


def kasteleyn(q, n):
    """M = M0 + mu*M1 as dicts {(qi,pi):1}; rows Q, cols P."""
    P, Q = PQ(q, n)
    pi = {c: i for i, c in enumerate(P)}
    M0, M1 = {}, {}
    for i, (x, y) in enumerate(Q):
        for d in ((1, 0), (-1, 0)):
            c = (x + d[0], y)
            if c in pi:
                M0[(i, pi[c])] = 1
        for d in ((0, 1), (0, -1)):
            c = (x, y + d[1])
            if c in pi:
                M1[(i, pi[c])] = 1
    return P, Q, M0, M1


def sym_blocks(q, n):
    """M_+ and M_- as (N, A0, A1) with entries M[a,b] +- M[a,Rb], orbit representatives."""
    P, Q, M0, M1 = kasteleyn(q, n)
    pset, qset = set(P), set(Q)
    for c in P:
        assert rot(c) in pset and rot(c) != c
    for c in Q:
        assert rot(c) in qset and rot(c) != c
    pi = {c: i for i, c in enumerate(P)}
    Prep = [c for c in P if c < rot(c)]
    Qrep = [c for c in Q if c < rot(c)]
    N = len(Prep)
    assert len(Qrep) == N and len(P) == len(Q) == 2 * N
    res = {}
    for sgn in (1, -1):
        A0 = [[0] * N for _ in range(N)]
        A1 = [[0] * N for _ in range(N)]
        qi = {c: i for i, c in enumerate(Q)}
        for a, ca in enumerate(Qrep):
            for b, cb in enumerate(Prep):
                ia = qi[ca]
                A0[a][b] = M0.get((ia, pi[cb]), 0) + sgn * M0.get((ia, pi[rot(cb)]), 0)
                A1[a][b] = M1.get((ia, pi[cb]), 0) + sgn * M1.get((ia, pi[rot(cb)]), 0)
        res[sgn] = (N, A0, A1)
    return res


def interp_det(N, A0, A1, degbound=None):
    """det(A0 + mu*A1) in Z[mu] by evaluation at 0..d and Newton interpolation."""
    if N == 0:
        return fmpz_poly([1])
    d = N if degbound is None else degbound
    vals = []
    for t in range(d + 1):
        vals.append(int(fmpz_mat(N, N, [A0[i][j] + t * A1[i][j] for i in range(N) for j in range(N)]).det()))
    # forward differences
    diffs = []
    cur = vals[:]
    for j in range(d + 1):
        diffs.append(cur[0])
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    res = fmpq_poly([0])
    b = fmpq_poly([1])
    xpoly = fmpq_poly([0, 1])
    for j in range(d + 1):
        if diffs[j]:
            res = res + b * diffs[j]
        b = b * (xpoly - j) / (j + 1)
    assert res.denom() == 1
    return fmpz_poly([int(c) for c in res.numer().coeffs()])


def Bmat(q, r):
    """rows Qf = {m' = r mod 2, |m'|<=r}, cols Pf = {m = r-1 mod 2, |m|<=r-1}; entries (c0,c1) meaning c0+c1*mu"""
    Qf = list(range(-r, r + 1, 2))
    Pf = list(range(-(r - 1), r, 2))
    B = {}
    for a in Qf:
        for b in Pf:
            c0 = 1 if abs(a - b) == 1 else 0
            c1 = 1 if abs(a - b) == q else 0
            if c0 or c1:
                B[(a, b)] = (c0, c1)
    return Qf, Pf, B


def Fmat(q, r):
    """F_r: returns (k, A0, A1)"""
    pi = (-1) ** (r + 1)
    Qf, Pf, B = Bmat(q, r)
    rows = [a for a in Qf if a > 0]
    cols = [b for b in Pf if b > 0] + ([0] if r % 2 == 1 else [])
    k = len(rows)
    assert len(cols) == k == (r + 1) // 2
    A0 = [[0] * k for _ in range(k)]
    A1 = [[0] * k for _ in range(k)]
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            e = B.get((a, b), (0, 0))
            if b != 0:
                e2 = B.get((a, -b), (0, 0))
                e = (e[0] + pi * e2[0], e[1] + pi * e2[1])
            A0[i][j], A1[i][j] = e
    return k, A0, A1


def chi(q, r):
    k, A0, A1 = Fmat(q, r)
    return interp_det(k, A0, A1)


def poly_at_i(p):
    """evaluate fmpz_poly at i -> (re, im) exact ints"""
    re = im = 0
    for j, c in enumerate(p.coeffs()):
        c = int(c)
        if j % 4 == 0: re += c
        elif j % 4 == 1: im += c
        elif j % 4 == 2: re -= c
        else: im -= c
    return re, im


def count_tilings(q, n):
    cs = sorted(cells(q, n), key=lambda c: (c[1], c[0]))
    idx = {c: i for i, c in enumerate(cs)}
    full = (1 << len(cs)) - 1
    import sys
    sys.setrecursionlimit(100000)

    @lru_cache(maxsize=None)
    def go(mask):
        if mask == full:
            return 1
        i = 0
        m = mask
        while m & 1:
            m >>= 1
            i += 1
        x, y = cs[i]
        tot = 0
        for c in ((x + 1, y), (x, y + 1)):
            j = idx.get(c)
            if j is not None and not (mask >> j) & 1:
                tot += go(mask | (1 << i) | (1 << j))
        return tot
    return go(0)
