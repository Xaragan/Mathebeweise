"""Aztec pillows (3-pillows): region, tiling counts, basic checks.

Cells are (x, y) = lower-left corner of a unit square.
Central rows y=0,1: x in [-n, n-1].
Row y=1+j (j>=1, 2n-4j>0): x in [-n+3j, n-1-j].
Row y=-j: x in [-n+j, n-1-3j].
"""
import sys
from fractions import Fraction

A112833 = [1, 2, 5, 20, 117, 1024, 13357, 259920, 7539421, 326177280,
           21040987113, 2024032315968, 290333133984905, 62102074862600192,
           19808204598680574457, 9421371079480456587520,
           6682097668647718038428569, 7067102111711681259234263040,
           11145503882824383823706372042925]


def rows(n):
    """list of (y, xmin, xmax) from top to bottom"""
    r = []
    if n == 0:
        return r
    j = 1
    up = []
    while 2 * n - 4 * j > 0:
        up.append((1 + j, -n + 3 * j, n - 1 - j))
        j += 1
    for t in reversed(up):
        r.append(t)
    r.append((1, -n, n - 1))
    r.append((0, -n, n - 1))
    j = 1
    while 2 * n - 4 * j > 0:
        r.append((-j, -n + j, n - 1 - 3 * j))
        j += 1
    return r


def cells(n):
    return [(x, y) for (y, a, b) in rows(n) for x in range(a, b + 1)]


def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    M = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        pk = M[k][k]
        rk = M[k]
        for i in range(k + 1, n):
            ri = M[i]
            f = ri[k]
            if f == 0:
                for j in range(k + 1, n):
                    ri[j] = ri[j] * pk // prev
            else:
                for j in range(k + 1, n):
                    ri[j] = (ri[j] * pk - f * rk[j]) // prev
            ri[k] = 0
        prev = pk
    return sign * M[n - 1][n - 1]


def kasteleyn(n):
    cs = cells(n)
    S = set(cs)
    black = [c for c in cs if (c[0] + c[1]) % 2 == 0]
    white = [c for c in cs if (c[0] + c[1]) % 2 == 1]
    wi = {c: i for i, c in enumerate(white)}
    M = [[0] * len(white) for _ in black]
    for i, (x, y) in enumerate(black):
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            c = (x + dx, y + dy)
            if c in S:
                w = 1 if dy == 0 else (-1 if x % 2 else 1)
                M[i][wi[c]] = w
    return M, black, white


def count(n):
    M, b, w = kasteleyn(n)
    if len(b) != len(w):
        return 0
    return abs(bareiss_det(M))


def small(N):
    a = [1, 2, 5, 5, 13, 16, 37, 45]
    while len(a) < N:
        m = len(a)
        a.append(2 * a[m - 2] + 2 * a[m - 4] + 2 * a[m - 6] - a[m - 8])
    return a[:N]


def isqrt_exact(v):
    import math
    r = math.isqrt(v)
    return r if r * r == v else None


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    s = small(N + 1)
    for n in range(N + 1):
        c = count(n)
        ok = (c == A112833[n]) if n < len(A112833) else None
        q, r = divmod(c, s[n])
        root = isqrt_exact(q) if r == 0 else None
        print(n, c, "oeis_ok=%s" % ok, "s=%d" % s[n], "l=%s" % root, flush=True)
