"""Rotation symmetry R:(x,y)->(-1-x,1-y) of the q-pillow.  M(mu): Q x P matrix, horizontal 1, vertical mu.
D(mu)=det M, D+ / D- = determinants on R-symmetric / R-antisymmetric functions.
Checks D = +-D+ D-, prints factorizations and gcd(D+, D-), and the Gaussian integer D+(i).
Usage: python qsym.py q n1 n2"""
import sys
from fractions import Fraction
from flint import fmpz_mat, fmpz_poly, fmpq_poly
from qpillow import cells


def interp(xs, ys):
    coef = [Fraction(y) for y in ys]
    m = len(xs)
    for k in range(1, m):
        for i in range(m - 1, k - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - k])
    poly = fmpq_poly([0])
    for i in range(m - 1, -1, -1):
        poly = poly * fmpq_poly([-xs[i], 1]) + fmpq_poly([int(coef[i].numerator)]) / int(coef[i].denominator)
    assert poly.denom() == 1
    return fmpz_poly([int(c) for c in poly.numer().coeffs()])


def setup(q, n):
    cs = cells(q, n)
    S = set(cs)
    R = lambda c: (-1 - c[0], 1 - c[1])
    assert all(R(c) in S for c in cs)
    P = [c for c in cs if (c[0] + c[1] - n) % 2 == 0]
    Q = [c for c in cs if (c[0] + c[1] - n) % 2 != 0]
    Po = [c for c in P if c <= R(c)]
    Qo = [c for c in Q if c <= R(c)]
    assert 2 * len(Po) == len(P) and 2 * len(Qo) == len(Q)
    return S, R, P, Q, Po, Qo


def entry(S, a, b, mu):
    """M[a,b] for Q-cell a, P-cell b."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    if abs(dx) + abs(dy) != 1:
        return 0
    return 1 if dy == 0 else mu


def dets(q, n, mu):
    S, R, P, Q, Po, Qo = setup(q, n)
    full = fmpz_mat([[entry(S, a, b, mu) for b in P] for a in Q]).det()
    plus = fmpz_mat([[entry(S, a, b, mu) + entry(S, a, R(b), mu) for b in Po] for a in Qo]).det()
    minus = fmpz_mat([[entry(S, a, b, mu) - entry(S, a, R(b), mu) for b in Po] for a in Qo]).det()
    return int(full), int(plus), int(minus)


def polys(q, n):
    S, R, P, Q, Po, Qo = setup(q, n)
    deg = len(P)
    xs = list(range(-(deg // 2) - 1, deg // 2 + 2))
    vals = [dets(q, n, x) for x in xs]
    return [interp(xs, [v[i] for v in vals]) for i in range(3)]


def gauss_eval(p):
    """p(i) as (re, im)."""
    re = im = 0
    for k, c in enumerate(int(c) for c in p.coeffs()):
        r = k % 4
        if r == 0: re += c
        elif r == 1: im += c
        elif r == 2: re -= c
        else: im -= c
    return re, im


if __name__ == "__main__":
    q, n1, n2 = map(int, sys.argv[1:4])
    for n in range(n1, n2 + 1):
        D, Dp, Dm = polys(q, n)
        ok = (D == Dp * Dm) or (D == -(Dp * Dm))
        G = Dp.gcd(Dm)
        a, b = gauss_eval(Dp)
        a2, b2 = gauss_eval(Dm)
        g = gauss_eval(G)
        print("q=%d n=%d  D=+-D+D-: %s  deg D=%d  deg gcd(D+,D-)=%d  D+(i)=%d%+di  D-(i)=%d%+di  a^2+b^2=%d  gcd(i)=%s" % (
            q, n, ok, D.degree(), G.degree(), a, b, a2, b2, a * a + b * b, g), flush=True)
        for name, pol in (("D+/gcd", Dp // G), ("D-/gcd", Dm // G)):
            print("    %s = %s" % (name, pol.factor()), flush=True)
