"""Root formula and limit for chi_r at mu = i.
P(w) = mu + w^(h-1) + w^h + mu w^(2h-1) = mu (w+1) prod_j (w - w_j)(w - 1/w_j),  |w_j| > 1.
Claim: chi_r(mu) = +- mu^e * det[w_j^b + eps w_j^-b]_{b = r/2+1..r/2+h-1} / det[w_j^c + eps w_j^-c]_{c = c0..},
eps = (-1)^(r+1), c = 1/2..h-3/2 (eps=+1) or 1..h-1 (eps=-1).
Checks |chi_r(i)| against the formula and prints s_r^2/(s_{r-1} s_{r+1}) and rho.
Usage: python qasym.py q nmax"""
import sys
from mpmath import mp, mpf, mpc, polyroots, matrix, det, fabs, sqrt
from qchi import chi
from qlimit import at_i
mp.dps = 60

def roots_big(q):
    h = (q + 1) // 2
    co = [0] * (q + 1)          # descending powers
    co[0] = mpc(0, 1); co[q] = mpc(0, 1)
    co[q - h] += 1; co[q - (h - 1)] += 1
    rs = polyroots(co, maxsteps=500, extraprec=200)
    big = [w for w in rs if fabs(w) > 1 + mpf(10) ** -20]
    unit = [w for w in rs if fabs(fabs(w) - 1) <= mpf(10) ** -20]
    return big, unit

def formula_abs(q, r, big):
    h = (q + 1) // 2
    eps = 1 if r % 2 == 1 else -1
    half = mpf(1) / 2
    bs = [mpf(r) / 2 + a for a in range(1, h)]
    cs = [(a - half) if eps == 1 else mpf(a) for a in range(1, h)]
    num = matrix(h - 1, h - 1); den = matrix(h - 1, h - 1)
    for j, w in enumerate(big):
        for a in range(h - 1):
            num[j, a] = w ** bs[a] + eps * w ** (-bs[a])
            den[j, a] = w ** cs[a] + eps * w ** (-cs[a])
    return fabs(det(num) / det(den))

if __name__ == "__main__":
    q, nmax = int(sys.argv[1]), int(sys.argv[2])
    h = (q + 1) // 2
    big, unit = roots_big(q)
    rho = mpf(1)
    for w in big: rho *= fabs(w) ** 2
    print("q=%d  #big=%d  unit-circle roots=%s  rho=%s" % (q, len(big), [complex(u) for u in unit], mp.nstr(rho, 12)))
    s = {}
    worst = mpf(0)
    for n in range(1, nmax + 1):
        r = n + h - 1
        a, b = at_i(chi(q, n)); s[n] = a * a + b * b
        f = formula_abs(q, r, big)
        worst = max(worst, fabs(f * f / s[n] - 1))
    print("max relative deviation |formula|^2 / s - 1 over n=1..%d: %s" % (nmax, mp.nstr(worst, 5)))
    for n in range(nmax - 8, nmax):
        print(n, "s_n^2/(s_{n-1} s_{n+1}) =", mp.nstr(mpf(s[n]) ** 2 / (mpf(s[n - 1]) * s[n + 1]), 10),
              " s_{n+1}/s_{n-1} =", mp.nstr(mpf(s[n + 1]) / s[n - 1], 10))
