"""For each root of Z (q-pillow), find the kernel of the Kasteleyn matrix, the shift eigenvalue Theta
(phi(x+q, y+1) = Theta phi(x, y)) and the roots w of  mu/Theta w^q + w^h + w^(h-1) + mu Theta.
Prints, for each mode, v = 1/mu^2, Theta, and for each w: |w| and N*arg(w)/(2 pi)."""
import sys, cmath, math
import numpy as np
from qpillow import cells, zpoly_u

def modes(q, n, verbose=True):
    h = (q + 1) // 2
    N = n + q
    Z = zpoly_u(q, n)
    co = [int(c) for c in Z.coeffs()]          # ascending in u
    us = np.roots(co[::-1])
    vs = sorted(set(round(float((-1 / u).real), 9) for u in us))
    cs = cells(q, n)
    S = set(cs)
    P = [c for c in cs if (c[0] + c[1] - n) % 2 == 0]
    Q = [c for c in cs if (c[0] + c[1] - n) % 2 != 0]
    pi_ = {c: i for i, c in enumerate(P)}
    out = []
    for v in vs:
        mu = 1 / math.sqrt(v)
        A = np.zeros((len(Q), len(P)))
        for i, (x, y) in enumerate(Q):
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                c = (x + dx, y + dy)
                if c in S:
                    A[i, pi_[c]] = 1 if dy == 0 else mu
        U, s, Vt = np.linalg.svd(A)
        g = int(np.sum(s < 1e-7))
        K = Vt[len(P) - g:].T                    # |P| x g
        pairs = [(pi_[c], pi_[(c[0] + q, c[1] + 1)]) for c in P if (c[0] + q, c[1] + 1) in S]
        if pairs:
            K0 = K[[a for a, b in pairs]]
            K1 = K[[b for a, b in pairs]]
            T, res, rk, _ = np.linalg.lstsq(K0, K1, rcond=None)
            thetas = np.linalg.eigvals(T)
            fit = np.linalg.norm(K0 @ T - K1)
        else:
            thetas, fit = [], float('nan')
        for th in thetas:
            ws = np.roots([mu / th] + [0] * (q - h - 1) + [1, 1] + [0] * (h - 2) + [mu * th])
            out.append((v, g, th, ws))
            if verbose:
                print(" v=%.6f sqrt=%.6f mult=%d fit=%.1e Theta=%.5f%+.5fi |Theta|=%.5f argTheta*N/pi=%.4f" % (
                    v, math.sqrt(v), g, fit, th.real, th.imag, abs(th), cmath.phase(th) * N / math.pi))
                for w in sorted(ws, key=lambda w: cmath.phase(w)):
                    print("      |w|=%.6f  N*arg/2pi=%9.5f   w^N=%.4f%+.4fi" % (
                        abs(w), N * cmath.phase(w) / (2 * math.pi), (w ** N).real, (w ** N).imag))
    return out

if __name__ == "__main__":
    q = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        print("q=%d n=%d N=%d" % (q, n, n + q))
        modes(q, n)
