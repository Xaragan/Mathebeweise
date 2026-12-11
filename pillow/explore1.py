"""Hanusa matrix P_n, z_n = det(P_n + i R_n), and char poly of X = R P^{-1}."""
import sys
from functools import lru_cache
from math import gcd, isqrt
from flint import fmpz_mat, fmpq_mat, fmpz_poly, fmpz
import sympy as sp
from pillow import small, A112833


@lru_cache(None)
def b(x, y, k):
    if y > x or 2 * y < x:
        return 0
    if x == k:
        return 1 if y == k else 0
    return b(x, y - 1, k) + b(x - 1, y, k) + b(x - 1, y - 1, k)


def P(n):
    return [[b(i, i, j) for j in range(n)] for i in range(n)]


def detZi(n):
    """det(P + iR) as (re, im) via fraction-free elimination over Z[i] using sympy for small n"""
    M = sp.Matrix(P(n))
    for i in range(n):
        M[i, n - 1 - i] += sp.I
    return sp.expand(M.det(method='bareiss'))


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    sys.setrecursionlimit(100000)
    s = small(N + 2)
    t = sp.symbols('t')
    for n in range(1, N + 1):
        Pm = fmpz_mat(P(n))
        Pinv = Pm.inv()  # fmpq_mat
        R = fmpz_mat([[1 if i + j == n - 1 else 0 for j in range(n)] for i in range(n)])
        X = fmpq_mat(R) * Pinv
        cp = X.charpoly()
        # count = det(I + X^2)
        I = fmpq_mat(n, n, [1 if i == j else 0 for i in range(n) for j in range(n)])
        cnt = (I + X * X).det()
        z = detZi(n) if n <= 14 else None
        zs = ""
        if z is not None:
            a, bb = sp.re(z), sp.im(z)
            g = gcd(int(a), int(bb))
            zs = "z=%s gcd=%d z/g=%s" % (z, g, sp.expand(z / g))
        fac = sp.factor_list(sp.Poly([int(c) for c in reversed(cp.coeffs())], t).as_expr())
        print(n, cnt, zs)
        print("   charpoly factors:", [(str(f), e) for f, e in fac[1]])
        sys.stdout.flush()
