"""Tests for the folded cylinder determinant chi (see qchi.py):
 (1) chi(mu) or chi(-mu) divides D+ as polynomials;  D+ = Gp * chi(+-mu);  is Gp(-mu) = +-Gp(mu)?
 (2) count / |chi(i)|^2 is a perfect square (count via determinant), n up to nmax2.
Usage: python qchi2.py q n1 n2 nmax2"""
import sys
from math import isqrt
from flint import fmpz_poly
from qsym import polys
from qchi import chi
from qlimit import at_i
from qpillow import count

def neg(p):
    return fmpz_poly([int(c) * (-1) ** k for k, c in enumerate(p.coeffs())])

if __name__ == "__main__":
    q, n1, n2, nmax2 = map(int, sys.argv[1:5])
    for n in range(n1, n2 + 1):
        D, Dp, Dm = polys(q, n)
        c = chi(q, n)
        res = []
        for name, cc in (("chi(mu)", c), ("chi(-mu)", neg(c))):
            quo, rem = divmod(Dp, cc) if cc.degree() > 0 else (Dp, fmpz_poly([0]))
            if rem == 0:
                res.append((name, quo == neg(quo) or quo == -neg(quo), at_i(quo)))
        print("q=%d n=%d r parity=%d  divides D+: %s" % (q, n, (n + (q + 1) // 2 - 1) % 2, res), flush=True)
    for n in range(1, nmax2 + 1):
        a, b = at_i(chi(q, n)); s = a * a + b * b
        N = count(q, n)
        l2, rem = divmod(N, s)
        print("q=%d n=%d  s=%d  s|count: %s  count/s square: %s" % (q, n, s, rem == 0, rem == 0 and isqrt(l2) ** 2 == l2), flush=True)
