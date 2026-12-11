from gauss import z, w_seq, gmul
from sympy import factorint
w = w_seq(41)
for n in range(1, 37):
    zz = z(n); ww = w[n]
    d = ww[0]**2 + ww[1]**2
    l = (zz[0]*ww[0] + zz[1]*ww[1]) // d
    N = n + 3
    f = factorint(abs(l))
    print(n, "N=%d" % N, "sign=%+d" % (1 if l > 0 else -1), {p: (e, p % N) for p, e in f.items()})
