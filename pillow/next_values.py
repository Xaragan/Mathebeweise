# Werte fuer n = 12..20: einmal ueber die Produktformel, einmal ueber direkte Zaehlung (Determinante).
import itertools, sys, time
from mpmath import mp, mpf, exp, pi, nint, mpc
from pillow import count, small, isqrt_exact
mp.dps = 400
def formula(n):
    N = n + 3
    z = [exp(2j * pi * mpf(k) / N) for k in range(N)]
    p = mpf(1)
    for b in range(1, N):
        for c in range(b + 1, N):       # Tripel {0,b,c}: Produkt = A^3
            s = z[0] + z[b] + z[c]
            p *= 1 + abs(s) ** 2
    a = p ** (mpf(1) / 3)
    r = nint(a)
    assert abs(a - r) < mpf(10) ** -200
    return int(r)
for n in range(12, 21):
    f = formula(n)
    s = small(n + 1)[n]
    assert f % s == 0
    l = isqrt_exact(f // s)
    t = time.time()
    d = count(n) if n <= 17 else None
    print(n, f, "=", s, "*", l, "^2", "| Determinante:", "gleich" if d == f else ("nicht gerechnet" if d is None else "ABWEICHUNG %d" % d), flush=True)
