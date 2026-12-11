"""chi_r(mu): determinant of the square folded block of the cylinder matrix B (r = n+h-1).
B[i][j] (i=0..r, j=0..r-1): 1 if j-i in {0,-1}, mu if j-i in {h-1,-h}.  Flip: i->r-i, j->r-1-j.
eps = (-1)^(r+1); columns: e_j + eps e_{r-1-j} (j < r/2), plus the middle column for r odd; rows i < ceil(r/2).
Test: |chi_r(i)|^2 == OEIS small-number statistic s_n (A112835/38/41/44).
Usage: python qchi.py nmax"""
import sys
from flint import fmpz_mat, fmpz_poly
from qsym import interp
from qlimit import at_i, S

def chi_matrix(q, n, mu):
    h = (q + 1) // 2
    r = n + h - 1
    def B(i, j):
        v = 0
        if 0 <= j < r:
            d = j - i
            if d in (0, -1): v += 1
            if d in (h - 1, -h): v += mu
        return v
    eps = 1 if r % 2 == 1 else -1
    k = (r + 1) // 2
    M = []
    for i in range(k):
        row = []
        for j in range(k):
            if r % 2 == 1 and j == k - 1:
                row.append(B(i, j))
            else:
                row.append(B(i, j) + eps * B(i, r - 1 - j))
        M.append(row)
    return M

def chi(q, n):
    h = (q + 1) // 2
    r = n + h - 1
    k = (r + 1) // 2
    xs = list(range(-(k // 2) - 1, k // 2 + 2))
    ys = [int(fmpz_mat(chi_matrix(q, n, x)).det()) if k else 1 for x in xs]
    return interp(xs, ys)

if __name__ == "__main__":
    nmax = int(sys.argv[1])
    for q in (3, 5, 7, 9):
        bad = []
        top = min(nmax, len(S[q]) - 1)
        for n in range(1, top + 1):
            a, b = at_i(chi(q, n))
            if a * a + b * b != S[q][n]:
                bad.append((n, a * a + b * b, S[q][n]))
        print("q=%d n=1..%d  mismatches (n, |chi(i)|^2, OEIS s):" % (q, top), bad, flush=True)
