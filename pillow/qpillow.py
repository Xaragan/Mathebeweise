"""q-pillows (q odd): region, tiling counts, weighted polynomial Z(t) = sum t^(#vertical dominoes).

Row y=1+j (j>=0): -n+q*j <= x <= n-1-j.   Row y=-j (j>=0): -n+j <= x <= n-1-q*j.
q=3 is the Aztec pillow, q=1 the Aztec diamond.
Usage: python qpillow.py q nmax [zmax]
"""
import sys
from fractions import Fraction
from flint import fmpz_mat, fmpz_poly, fmpq_poly

OEIS = {
    5: [1, 2, 5, 13, 52, 261, 1666, 14400, 159250, 2308545, 43718544, 1079620569, 34863330980,
        1466458546176, 80646187346132, 5787269582487581, 541901038236234048,
        66279540183479379277, 10578427028263503488000],
    7: [1, 2, 5, 13, 34, 136, 666, 3577, 23353, 200704, 2062593, 24878084, 373006265, 6917185552,
        153624835953, 4155902941554, 138450383756352, 5602635336941568, 274540864716936000,
        16486029239132118530],
    9: [1, 2, 5, 13, 34, 89, 356, 1737, 9065, 49610, 325832, 2795584, 28098632, 310726442,
        3877921669, 58896208285, 1083370353616, 22901813128125, 548749450880000, 15471093192996501],
}


def cells(q, n):
    cs = []
    j = 0
    while -n + q * j <= n - 1 - j:
        cs += [(x, 1 + j) for x in range(-n + q * j, n - j)]
        cs += [(x, -j) for x in range(-n + j, n - q * j)]
        j += 1
    return cs


def matrix(q, n, tv):
    cs = cells(q, n)
    S = set(cs)
    black = [c for c in cs if (c[0] + c[1]) % 2 == 0]
    white = [c for c in cs if (c[0] + c[1]) % 2 == 1]
    if len(black) != len(white):
        return None
    wi = {c: i for i, c in enumerate(white)}
    M = [[0] * len(white) for _ in black]
    for i, (x, y) in enumerate(black):
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            c = (x + dx, y + dy)
            if c in S:
                M[i][wi[c]] = 1 if dy == 0 else tv * (-1 if x % 2 else 1)
    return M


def count(q, n):
    if n == 0:
        return 1
    M = matrix(q, n, 1)
    return abs(int(fmpz_mat(M).det()))


def zpoly_u(q, n):
    """Z as fmpz_poly in u = t^2 (Z is even in t)."""
    size = len(matrix(q, n, 1))
    deg = size // 2 + 1  # degree in u is at most size/2
    xs = list(range(1, deg + 2))
    ys = [abs(int(fmpz_mat(matrix(q, n, tv)).det())) for tv in xs]
    # interpolate in u = tv^2
    us = [x * x for x in xs]
    # Newton divided differences
    coef = [Fraction(y) for y in ys]
    m = len(us)
    for k in range(1, m):
        for i in range(m - 1, k - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (us[i] - us[i - k])
    poly = fmpq_poly([0])
    for i in range(m - 1, -1, -1):
        poly = poly * fmpq_poly([-us[i], 1]) + fmpq_poly([int(coef[i].numerator)]) / int(coef[i].denominator)
    assert poly.denom() == 1
    return fmpz_poly([int(c) for c in poly.numer().coeffs()])


if __name__ == "__main__":
    q = int(sys.argv[1])
    nmax = int(sys.argv[2])
    zmax = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    ref = OEIS.get(q)
    for n in range(nmax + 1):
        c = count(q, n)
        ok = (c == ref[n]) if ref and n < len(ref) else None
        print("q=%d n=%d count=%d oeis_ok=%s" % (q, n, c, ok), flush=True)
    for n in range(1, zmax + 1):
        Z = zpoly_u(q, n)
        cont, facs = Z.factor()
        print("q=%d n=%d deg_u=%d Z(1)=%d" % (q, n, Z.degree(), int(Z(1))))
        for f, e in facs:
            print("   (%s)^%d" % (f, e))
