"""Verify explicit null vectors of the Kasteleyn pencil H + i t V of the pillow.
For a 3-subset T={a,b,c} of Z_N (N=n+3) with S=sum zeta^a != 0:
 rho = -S/(zeta^sigma conj(S)), w_j = rho zeta^{a_j}, Theta^2 = -rho^3 zeta^sigma, mu = -Theta/(rho S) = +-1/|S|
 phi(x,y) = Theta^y g(x-3y), g(k) = sum_j d_j w_j^{(k-k0)/2}, d = (w2-w3, w3-w1, w1-w2), k0 = -n-6
on black cells (n even) or white cells (n odd); equation at the other colour:
 phi(x+1,y)+phi(x-1,y)+mu(phi(x,y+1)+phi(x,y-1)) = 0, with phi=0 outside the pillow.
"""
import cmath, math, itertools, sys
from pillow import cells

def check(n, verbose=False):
    N = n + 3
    zeta = cmath.exp(2j * math.pi / N)
    cs = set(cells(n))
    col = 0 if n % 2 == 0 else 1          # colour class carrying phi: (x+y)%2 == col
    worst = 0.0
    seen = set()
    cnt = 0
    for T in itertools.combinations(range(N), 3):
        key = min(tuple(sorted((a + s) % N for a in T)) for s in range(N))
        if key in seen:
            continue
        seen.add(key)
        S = sum(zeta ** a for a in T)
        if abs(S) < 1e-9:
            continue
        sig = sum(T)
        rho = -S / (zeta ** sig * S.conjugate())
        w = [rho * zeta ** a for a in T]
        for sign in (1, -1):
            Theta = sign * cmath.sqrt(-rho ** 3 * zeta ** sig)
            mu = -Theta / (rho * S)
            d = (w[1] - w[2], w[2] - w[0], w[0] - w[1])
            k0 = -n - 6
            def g(k):
                e = (k - k0) / 2
                return sum(dj * wj ** e for dj, wj in zip(d, w))
            def phi(x, y):
                if (x, y) not in cs:
                    return 0
                return Theta ** y * g(x - 3 * y)
            err = 0.0
            nrm = 0.0
            for (x, y) in cs:
                if (x + y) % 2 == col:
                    nrm = max(nrm, abs(phi(x, y)))
                else:
                    r = phi(x + 1, y) + phi(x - 1, y) + mu * (phi(x, y + 1) + phi(x, y - 1))
                    err = max(err, abs(r))
            cnt += 1
            worst = max(worst, err / max(nrm, 1e-300))
            if verbose:
                print(T, "mu=%.6f%+.6fi" % (mu.real, mu.imag), "1/|S|=%.6f" % (1 / abs(S)), "relerr=%.2e" % (err / nrm), "norm=%.3e" % nrm)
    return cnt, worst

for n in range(1, 15):
    c, w = check(n)
    print("n=%d  null vectors=%d  worst relative residual=%.2e" % (n, c, w))
