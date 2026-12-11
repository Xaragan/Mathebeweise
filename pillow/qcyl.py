"""Cylinder polynomial g(mu) = gcd of maximal minors of B = H + mu V  ((N-h+1) x (N-h)),
rows m_Q, columns m_P, H[mQ, mQ+-1] = 1, V[mQ, mQ+-q] = 1.
Claim to test: (D+/G)(D-/G) divides g(mu) g(-mu), G = gcd(D+, D-).
Usage: python qcyl.py q n1 n2"""
import sys
from flint import fmpz_mat, fmpz_poly
from qsym import polys, interp

def cyl(q, n):
    h = (q + 1) // 2
    mP = [m for m in range(-(n + h - 2), n + h - 1) if (m - n - h) % 2 == 0]
    mQ = [m for m in range(-(n + h - 1), n + h) if (m - n - h - 1) % 2 == 0]
    assert len(mQ) == len(mP) + 1
    idx = {m: i for i, m in enumerate(mP)}
    def mat(mu):
        B = [[0] * len(mP) for _ in mQ]
        for i, m in enumerate(mQ):
            for d, w in ((1, 1), (-1, 1), (q, mu), (-q, mu)):
                if m + d in idx:
                    B[i][idx[m + d]] += w
        return B
    deg = len(mP)
    xs = list(range(-(deg // 2) - 1, deg // 2 + 2))
    g = None
    for drop in range(len(mQ)):
        ys = [int(fmpz_mat([r for i, r in enumerate(mat(x)) if i != drop]).det()) for x in xs]
        p = interp(xs, ys)
        g = p if g is None else g.gcd(p)
    return g

if __name__ == "__main__":
    q, n1, n2 = map(int, sys.argv[1:4])
    for n in range(n1, n2 + 1):
        D, Dp, Dm = polys(q, n)
        G = Dp.gcd(Dm)
        S = (Dp // G) * (Dm // G)
        g = cyl(q, n)
        gm = fmpz_poly([int(c) * (-1) ** k for k, c in enumerate(g.coeffs())])
        prod = g * gm
        lcS = int(S.coeffs()[-1])
        rem = (prod * abs(lcS) ** (prod.degree() + 1)) % S if S.degree() > 0 else fmpz_poly([0])
        print("q=%d n=%d deg D=%d deg G=%d deg S=%d deg g=%d  S | g(mu)g(-mu): %s   bound 2(N-h)=%d" % (
            q, n, D.degree(), G.degree(), S.degree(), g.degree(), rem == 0, 2 * (n + q - (q + 1) // 2)), flush=True)
        print("     g =", g.factor())
