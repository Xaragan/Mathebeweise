"""Independent referee code for q-Kissen-Beweis.md (does not import the author's scripts)."""
from flint import fmpz_poly

X = fmpz_poly([0, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([0])


def region(q, n):
    """Cells (x, y) straight from the definition in Section 1."""
    cells = set()
    j = 0
    while True:
        a, b = -n + q * j, n - 1 - j
        if a > b:
            break
        for x in range(a, b + 1):
            cells.add((x, 1 + j))
        for x in range(-n + j, n - 1 - q * j + 1):
            cells.add((x, -j))
        j += 1
    return cells


def sm(x, y, q):
    h = (q + 1) // 2
    return (x + y, x - q * y + h)


def xy(s, m, q):
    h = (q + 1) // 2
    y, r = divmod(s - m + h, 2 * h)
    assert r == 0
    return (s - y, y)


def tilings_poly(cells):
    """Z(t) as coefficient list, by broken-profile transfer (no determinants).
    Kronecker substitution t = 2^B."""
    xs = [c[0] for c in cells]
    ys = [c[1] for c in cells]
    x0, y0 = min(xs), min(ys)
    W, H = max(xs) - x0 + 1, max(ys) - y0 + 1
    B = len(cells) + 2
    if H <= W:   # minor direction = y  -> minor-direction domino is vertical
        A_, Hm = W, H
        inr = lambda a, b: (a + x0, b + y0) in cells
        wminor, wmajor = 1 << B, 1
    else:
        A_, Hm = H, W
        inr = lambda a, b: (b + x0, a + y0) in cells
        wminor, wmajor = 1, 1 << B
    states = {0: 1}
    top = 1 << (Hm - 1)
    for idx in range(A_ * Hm):
        a, b = divmod(idx, Hm)
        new = {}
        here = inr(a, b)
        can_minor = here and b + 1 < Hm and inr(a, b + 1)
        can_major = here and a + 1 < A_ and inr(a + 1, b)
        for mask, val in states.items():
            if (not here) or (mask & 1):
                k = mask >> 1
                new[k] = new.get(k, 0) + val
                continue
            if can_minor and not (mask & 2):
                k = (mask | 2) >> 1
                new[k] = new.get(k, 0) + val * wminor
            if can_major:
                k = (mask >> 1) | top
                new[k] = new.get(k, 0) + val * wmajor
        states = new
    z = states.get(0, 0)
    coeffs = []
    while z:
        coeffs.append(z & ((1 << B) - 1))
        z >>= B
    return coeffs


def det_bareiss(Min):
    n = len(Min)
    if n == 0:
        return ONE
    A = [row[:] for row in Min]
    sign = 1
    prev = ONE
    for k in range(n - 1):
        if A[k][k] == ZERO:
            for r in range(k + 1, n):
                if A[r][k] != ZERO:
                    A[k], A[r] = A[r], A[k]
                    sign = -sign
                    break
            else:
                return ZERO
        akk = A[k][k]
        rowk = A[k]
        for i in range(k + 1, n):
            aik = A[i][k]
            rowi = A[i]
            if aik == ZERO:
                for j in range(k + 1, n):
                    rowi[j] = (rowi[j] * akk) // prev
            else:
                for j in range(k + 1, n):
                    rowi[j] = (rowi[j] * akk - aik * rowk[j]) // prev
        prev = akk
    return A[n - 1][n - 1] * sign


def pq_cells(q, n):
    cells = region(q, n)
    P = sorted(c for c in cells if (c[0] + c[1] - n) % 2 == 0)
    Q = sorted(c for c in cells if (c[0] + c[1] - n) % 2 != 0)
    return cells, P, Q


def M_entries(P, Q):
    """dict (qi, pi) -> 'h' or 'v' built from the (x,y) adjacency (not from (s,m))."""
    pidx = {c: i for i, c in enumerate(P)}
    ent = {}
    for qi, (x, y) in enumerate(Q):
        for d, kind in (((1, 0), 'h'), ((-1, 0), 'h'), ((0, 1), 'v'), ((0, -1), 'v')):
            c = (x + d[0], y + d[1])
            if c in pidx:
                ent[(qi, pidx[c])] = kind
    return ent


def M_matrix(P, Q):
    ent = M_entries(P, Q)
    Mx = [[ZERO] * len(P) for _ in Q]
    for (i, j), k in ent.items():
        Mx[i][j] = ONE if k == 'h' else X
    return Mx


def Rcell(c):
    return (-1 - c[0], 1 - c[1])


def M_pm(P, Q, sign):
    ent = M_entries(P, Q)
    pidx = {c: i for i, c in enumerate(P)}
    repP = [c for c in P if c < Rcell(c)]
    repQ = [c for c in Q if c < Rcell(c)]
    qidx = {c: i for i, c in enumerate(Q)}
    Mx = [[ZERO] * len(repP) for _ in repQ]
    for i, a in enumerate(repQ):
        for j, b in enumerate(repP):
            v = ZERO
            k = ent.get((qidx[a], pidx[b]))
            if k:
                v = v + (ONE if k == 'h' else X)
            k = ent.get((qidx[a], pidx[Rcell(b)]))
            if k:
                v = v + sign * (ONE if k == 'h' else X)
            Mx[i][j] = v
    return Mx


def frakP(q, n):
    h = (q + 1) // 2
    return [m for m in range(-(n + h - 2), n + h - 1) if (m - n - h) % 2 == 0]


def frakQ(q, n):
    h = (q + 1) // 2
    return [m for m in range(-(n + h - 1), n + h) if (m - n - h + 1) % 2 == 0]


def B_matrix(q, n, mu=X, one=ONE, zero=ZERO):
    fp, fq = frakP(q, n), frakQ(q, n)
    ci = {m: i for i, m in enumerate(fp)}
    Bm = [[zero] * len(fp) for _ in fq]
    for i, m in enumerate(fq):
        for d, w in ((1, one), (-1, one), (q, mu), (-q, mu)):
            if m + d in ci:
                Bm[i][ci[m + d]] = Bm[i][ci[m + d]] + w
    return Bm


def g_poly(q, n):
    Bm = B_matrix(q, n)
    g = ZERO
    minors = []
    for r in range(len(Bm)):
        d = det_bareiss([row for i, row in enumerate(Bm) if i != r])
        minors.append(d)
        g = g.gcd(d)
    if g.coeffs()[-1] < 0:
        g = -g
    return g, minors


def at_i(p):
    """value at mu = i as exact Gaussian integer (re, im)"""
    re = im = 0
    for k, c in enumerate(p.coeffs()):
        c = int(c)
        r = k % 4
        if r == 0: re += c
        elif r == 1: im += c
        elif r == 2: re -= c
        else: im -= c
    return re, im


def flip(p):
    """p(-mu)"""
    return fmpz_poly([c if k % 2 == 0 else -c for k, c in enumerate(p.coeffs())])


def pm_equal(a, b):
    return a == b or a == -b
