"""Exploration: g_n(i), minor m_0(i), ratio, for the cylinder matrix. Usage: python qlimit2.py q nmax"""
import sys
from flint import fmpz_mat, fmpz_poly
from qsym import interp
from qlimit import at_i, S

def minors(q, n, drops):
    h = (q + 1) // 2
    r = n + h - 1
    def mat(mu):
        B = [[0] * r for _ in range(r + 1)]
        for i in range(r + 1):
            for d, w in ((0, 1), (-1, 1), (h - 1, mu), (-h, mu)):
                j = i + d
                if 0 <= j < r:
                    B[i][j] += w
        return B
    xs = list(range(-(r // 2) - 1, r // 2 + 2))
    out = []
    for drop in drops(r):
        ys = [int(fmpz_mat([row for i, row in enumerate(mat(x)) if i != drop]).det()) for x in xs]
        out.append(interp(xs, ys))
    return out

if __name__ == "__main__":
    q, nmax = int(sys.argv[1]), int(sys.argv[2])
    for n in range(1, nmax + 1):
        ms = minors(q, n, lambda r: sorted(set([0, 1, 2, r // 2, r // 3])))
        g = ms[0]
        for p in ms[1:]:
            g = g.gcd(p)
        c0 = ms[0] // g
        a, b = at_i(g); t = a * a + b * b
        x, y = at_i(ms[0]); u, v = at_i(c0)
        s = S[q][n] if n < len(S[q]) else None
        print(n, "g(i)=", (a, b), "t=", t, "t/s=", (t // s if s else None), "m0(i)=", (x, y), "c0(i)=", (u, v), "deg g=", g.degree(), "deg c0=", c0.degree(), flush=True)
