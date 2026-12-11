"""Factor Z (q-pillow) as polynomial in v = -1/u, print factors, multiplicities and discriminant primes.
Usage: python qfactors.py q n1 n2"""
import sys
import sympy as sp
from qpillow import zpoly_u

v = sp.symbols('v')
q, n1, n2 = map(int, sys.argv[1:4])
for n in range(n1, n2 + 1):
    Z = zpoly_u(q, n)
    co = [int(c) for c in Z.coeffs()]       # ascending in u ; Z(u) = sum c_k u^k
    d = len(co) - 1
    # v^d Z(-1/v) = sum c_k (-1)^k v^(d-k)
    P = sp.Poly(sum(co[k] * (-1) ** k * v ** (d - k) for k in range(d + 1)), v)
    _, facs = P.factor_list()
    print("q=%d n=%d N=%d deg=%d Z(1)=%d" % (q, n, n + q, d, sum(co)), flush=True)
    for f, e in sorted(facs, key=lambda fe: (fe[1], fe[0].degree())):
        disc = sp.factorint(abs(int(f.discriminant()))) if f.degree() > 1 else {}
        print("   mult=%d deg=%d disc=%s  %s   value(1+v)=%s" % (e, f.degree(), dict(disc), f.as_expr(),
              abs(int(f.eval(-1)))), flush=True)
