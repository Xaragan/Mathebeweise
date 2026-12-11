"""z_n = det(P_n + i R_n) over Z[i] by fraction-free elimination; w_n Lucas sequence; l_n = z_n / w_n."""
import sys
from functools import lru_cache
from math import gcd

sys.setrecursionlimit(1000000)


@lru_cache(None)
def b(x, y, k):
    if y > x or 2 * y < x:
        return 0
    if x == k:
        return 1 if y == k else 0
    return b(x, y - 1, k) + b(x - 1, y, k) + b(x - 1, y - 1, k)


def P(n):
    return [[b(i, i, j) for j in range(n)] for i in range(n)]


def gmul(a, c):
    return (a[0] * c[0] - a[1] * c[1], a[0] * c[1] + a[1] * c[0])


def gsub(a, c):
    return (a[0] - c[0], a[1] - c[1])


def gdiv(a, c):
    # exact division in Z[i]
    d = c[0] * c[0] + c[1] * c[1]
    re = a[0] * c[0] + a[1] * c[1]
    im = a[1] * c[0] - a[0] * c[1]
    assert re % d == 0 and im % d == 0, (a, c)
    return (re // d, im // d)


def gdet(M):
    n = len(M)
    if n == 0:
        return (1, 0)
    M = [row[:] for row in M]
    sign = 1
    prev = (1, 0)
    for k in range(n - 1):
        if M[k][k] == (0, 0):
            sw = next((i for i in range(k + 1, n) if M[i][k] != (0, 0)), None)
            if sw is None:
                return (0, 0)
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            f = M[i][k]
            ri, rk = M[i], M[k]
            for j in range(k + 1, n):
                ri[j] = gdiv(gsub(gmul(ri[j], pk), gmul(f, rk[j])), prev)
        prev = pk
    d = M[n - 1][n - 1]
    return (sign * d[0], sign * d[1])


def z(n):
    Pm = P(n)
    M = [[(Pm[i][j], 1 if i + j == n - 1 else 0) for j in range(n)] for i in range(n)]
    return gdet(M)


def w_seq(N):
    """w_n for n=0..N-1 (convention from data): w0=1,w1=1+i,w2=2-i,w3=2+i, w_{n+2}=(1-i)w_n+w_{n-2}"""
    w = [(1, 0), (1, 1), (2, -1), (2, 1)]
    while len(w) < N:
        m = len(w)
        w.append(tuple(map(sum, zip(gmul((1, -1), w[m - 2]), w[m - 4]))))
    return w[:N]


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    w = w_seq(N + 1)
    for n in range(0, N + 1):
        zz = z(n)
        ww = w[n]
        # try all units
        res = None
        for u in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            for cj in (0, 1):
                wc = (ww[0], -ww[1]) if cj else ww
                t = gmul(wc, u)
                d = t[0] * t[0] + t[1] * t[1]
                re = zz[0] * t[0] + zz[1] * t[1]
                im = zz[1] * t[0] - zz[0] * t[1]
                if im == 0 and re % d == 0:
                    res = (re // d, u, cj)
                    break
            if res:
                break
        print(n, "z=", zz, "w=", ww, "l,unit,conj=", res, flush=True)
