"""Checks for the elementary lemmas in Beweis.md."""
import itertools, math, cmath
import sympy as sp
from pillow import cells, small

ok = True
# Lemma 2.1: region = {|s|<=n, |m|<=n+1}
for n in range(1, 41):
    cs = set(cells(n))
    R = set()
    for x in range(-3*n-5, 3*n+6):
        for y in range(-n-3, n+4):
            if abs(x+y) <= n and abs(x-3*y+2) <= n+1:
                R.add((x, y))
    if cs != R: ok = False; print("Lemma 2.1 FAILS", n)
    P = sum(1 for (x,y) in cs if (x+y-n) % 2 == 0)
    exp = n*(n+2)//2 if n % 2 == 0 else (n+1)**2//2
    if P != exp or 2*P != len(cs): ok = False; print("|P| FAILS", n)
print("Lemma 2.1 and |P| checked for n<=40")

# Lemma 6.1: E formula, and |P| - 2E = 2*floor((n+1)(n+2)/6)
def E_count(n): return sum(1 for j in range(0, n+1) for u in range(0, j) if 2*j+u <= n-1)
def E_formula(n): return sum(range(1, n//3+1)) + sum(n-2*j for j in range(n//3+1, (n-1)//2+1))
for n in range(1, 400):
    P = n*(n+2)//2 if n % 2 == 0 else (n+1)**2//2
    if E_count(n) != E_formula(n) or P - 2*E_count(n) != 2*((n+1)*(n+2)//6):
        ok = False; print("E FAILS", n)
print("E formula and |P|-2E = 2w checked for n<400")
k = sp.symbols('k', integer=True, nonnegative=True)
for r in range(6):
    n = 6*k + r
    q = 2*k + r//3
    h = (n-2)/2 if r % 2 == 0 else (n-1)/2
    E = q*(q+1)/2 + (h-q)*(n-h-q-1)
    P = n*(n+2)/2 if r % 2 == 0 else (n+1)**2/2
    w = ((n+1)*(n+2) - ((r+1)*(r+2) % 6))/6
    d = sp.simplify(P - 2*E - 2*w)
    print("  n = 6k+%d: |P| - 2E - 2w = %s" % (r, d))
    if d != 0: ok = False

# Lemma 6.2: number of classes with S != 0
for N in range(4, 60):
    seen = set(); nz = 0
    z = cmath.exp(2j*math.pi/N)
    for T in itertools.combinations(range(N), 3):
        key = min(tuple(sorted((a+s) % N for a in T)) for s in range(N))
        if key in seen: continue
        seen.add(key)
        if abs(sum(z**a for a in T)) > 1e-9: nz += 1
    if nz != (N-1)*(N-2)//6: ok = False; print("Lemma 6.2 FAILS", N)
print("Lemma 6.2 checked for N<60")

# s_n as a product, against the recurrence
s = small(60)
for n in range(0, 60):
    N = n+3
    p = 1.0
    for d in range(1, (N-1)//2+1):
        p *= 1 + (1 + 2*math.cos(2*math.pi*d/N))**2
    if abs(p - s[n]) > 1e-6*max(1, s[n]): ok = False; print("s_n FAILS", n, p, s[n])
print("s_n product = recurrence checked for n<60")
print("ALL OK" if ok else "FAILURE")
