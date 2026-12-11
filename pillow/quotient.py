"""Quotient graph Q_n of the pillow under the 180-degree rotation.

Vertices: cells of the upper half (rows y>=1).  Edges: grid edges, plus arches
(x,1) ~ (-x-1,1) for x=0..n-1.  The arch x=0 (e0) is parallel to the grid edge c.
Brute-force count of matchings by type (does it use c / e0 / neither).
"""
import sys
from functools import lru_cache
from pillow import rows, count, small


def half_cells(n):
    return [(x, y) for (y, a, b) in rows(n) if y >= 1 for x in range(a, b + 1)]


def graph(n):
    cs = half_cells(n)
    idx = {c: i for i, c in enumerate(cs)}
    edges = []  # (u, v, kind)
    for (x, y) in cs:
        if (x + 1, y) in idx:
            kind = 'c' if (y == 1 and x == -1) else 'g'
            edges.append((idx[(x, y)], idx[(x + 1, y)], kind))
        if (x, y + 1) in idx:
            edges.append((idx[(x, y)], idx[(x, y + 1)], 'g'))
    for x in range(0, n):
        kind = 'e0' if x == 0 else 'a'
        edges.append((idx[(x, 1)], idx[(-x - 1, 1)], kind))
    return cs, edges


def count_types(n):
    cs, edges = graph(n)
    m = len(cs)
    adj = [[] for _ in range(m)]
    for u, v, k in edges:
        adj[u].append((v, k))
        adj[v].append((u, k))
    from collections import Counter
    res = Counter()

    @lru_cache(None)
    def go(mask, flag):
        # returns dict-like tuple counts: (#arches parity ignored) -> counts by flag
        if mask == (1 << m) - 1:
            return 1
        i = 0
        while mask >> i & 1:
            i += 1
        tot = 0
        for v, k in adj[i]:
            if not (mask >> v & 1) and v > i:
                if k in ('c', 'e0'):
                    continue
                tot += go(mask | 1 << i | 1 << v, flag)
        return tot

    # N: matchings using neither c nor e0; C: matchings using c
    N = go(0, 0)
    cu = [i for i, c in enumerate(cs) if c in ((-1, 1), (0, 1))]
    C = go((1 << cu[0]) | (1 << cu[1]), 0)
    return N, C


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for n in range(1, N + 1):
        Nn, C = count_types(n)
        print(n, "N=%d C=%d" % (Nn, C), "(N+C)^2+C^2=%d" % ((Nn + C) ** 2 + C * C), "count=%d" % count(n))
