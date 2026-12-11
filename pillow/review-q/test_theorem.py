"""Tests Section 1 definition, Lemma 2.1, Lemma 3.2, Kasteleyn claim, theorem parts 1-3, corollary."""
import sys, time
from rlib import *

def run(q, n, verbose=True):
    h = (q + 1) // 2
    fails = []
    cells, P, Q = pq_cells(q, n)
    # Lemma 2.1 (brute force over a big box)
    box = set()
    for x in range(-3 * n - 3 * q - 3, 3 * n + 3 * q + 4):
        for y in range(-2 * n - 3, 2 * n + 4):
            s, m = sm(x, y, q)
            if abs(s) <= n and abs(m) <= n + h - 1:
                box.add((x, y))
    if box != cells: fails.append('Lemma2.1')
    if len(P) != len(Q): fails.append('|P|!=|Q|')
    # R preserves region and colours, no fixed cell
    for c in cells:
        rc = Rcell(c)
        if rc not in cells or rc == c or ((rc[0] + rc[1]) - (c[0] + c[1])) % 2:
            fails.append('R'); break
        s, m = sm(*c, q); s2, m2 = sm(*rc, q)
        if (s2, m2) != (-s, -m): fails.append('R-coords'); break
    # P/Q description in (s,m)
    fp, fq = frakP(q, n), frakQ(q, n)
    if len(fp) != n + h - 1 or len(fq) != n + h: fails.append('frak sizes')
    for c in P:
        s, m = sm(*c, q)
        if m not in fp or abs(s) > n: fails.append('P desc'); break
    for c in Q:
        s, m = sm(*c, q)
        if m not in fq or abs(s) > n - 1: fails.append('Q desc'); break
    # Lemma 3.2
    K = (n - 1) // h + 1
    Pmn = [c for c in P if sm(*c, q)[0] == -n]
    upper = sorted(sm(*c, q)[0] for c in Q if sm(*c, q)[1] == n + h - 1)
    s0 = n - 1 - 2 * h * (K - 1)
    if len(Pmn) != K: fails.append('K=|P_-n|')
    if upper != [s0 + 2 * h * j for j in range(K)]: fails.append('upper cells')
    if not (s0 > -n and s0 - 2 * h <= -n): fails.append('s0')
    # tilings without determinants
    Zc = tilings_poly(cells)
    ntil = sum(Zc)
    # D
    D = det_bareiss(M_matrix(P, Q))
    Dc = [int(c) for c in D.coeffs()]
    # D(it) = c Z(t): d_k i^k = c z_k
    ok = False
    for c in (1, -1):
        good = True
        for k in range(max(len(Dc), len(Zc))):
            d = Dc[k] if k < len(Dc) else 0
            z = Zc[k] if k < len(Zc) else 0
            if k % 2:
                if d != 0 or z != 0: good = False
            else:
                if d * (-1) ** (k // 2) != c * z: good = False
        ok = ok or good
    if not ok: fails.append('Kasteleyn D(it)=cZ(t)')
    re, im = at_i(D)
    if re * re + im * im != ntil * ntil: fails.append('|D(i)|')
    if Zc[0] != 1 or abs(Dc[0]) != 1: fails.append('Z(0)')
    # D+-, symmetric decomposition
    Dp = det_bareiss(M_pm(P, Q, 1))
    Dm = det_bareiss(M_pm(P, Q, -1))
    if not pm_equal(D, Dp * Dm): fails.append('D=+-D+D-')
    if not pm_equal(Dm, flip(Dp)): fails.append('D-(mu)=+-D+(-mu)')
    if abs(int(Dp.coeffs()[0])) != 1 or abs(int(Dm.coeffs()[0])) != 1: fails.append('D+-(0)')
    G = Dp.gcd(Dm)
    Sp, rp = divmod(Dp, G); Sm, rm = divmod(Dm, G)
    if rp != ZERO or rm != ZERO: fails.append('S+- not integral')
    if Sp.gcd(Sm).degree() != 0: fails.append('S+,S- not coprime')
    if not pm_equal(G, flip(G)): fails.append('G parity')
    if not pm_equal(Sm, flip(Sp)): fails.append('S-(mu)=+-S+(-mu)')
    if not pm_equal(D, G * G * Sp * Sm): fails.append('part1')
    if abs(int(G.coeffs()[0])) != 1: fails.append('G(0)')
    # g
    g, minors = g_poly(q, n)
    if abs(int(g.coeffs()[0])) != 1: fails.append('g(0)')
    if g.degree() > n + h - 1: fails.append('deg g')
    gg = g * flip(g)
    quo, rem = divmod(gg, Sp * Sm)
    if rem != ZERO: fails.append('PART3 S+S- | g g(-)')
    equality = (quo.degree() == 0)
    if (Sp * Sm).degree() > 2 * n + q - 1: fails.append('deg bound')
    # corollary
    Gr, Gi = at_i(G)
    if Gr != 0 and Gi != 0: fails.append('G(i) not real/imag')
    l = abs(Gr) + abs(Gi)
    sr, si = at_i(Sp)
    s_ = sr * sr + si * si
    a = Gr * sr - Gi * si; b = Gr * si + Gi * sr
    if a * a + b * b != ntil: fails.append('a^2+b^2')
    if l * l * s_ != ntil: fails.append('l^2 s')
    if a % l or b % l: fails.append('l|a,b')
    gr, gi = at_i(g)
    g2 = gr * gr + gi * gi
    if s_ == 0 or g2 % s_: fails.append('s | |g(i)|^2')
    if s_ > 4 ** (n + h - 1): fails.append('bound')
    if g2 > 4 ** (n + h - 1): fails.append('g bound')
    if verbose:
        print(f"q={q} n={n:2d} cells={len(cells):3d} K={K} #AP={ntil} l={l} a={a} b={b} s={s_} "
              f"|g(i)|^2={g2} degG={G.degree()} degS+={Sp.degree()} deg g={g.degree()} "
              f"S+S-=+-g g(-):{equality}  {'OK' if not fails else 'FAIL ' + str(fails)}", flush=True)
    return fails, ntil, l, s_

if __name__ == '__main__':
    lim = {1: 8, 3: 10, 5: 11, 7: 10, 9: 9}
    allf = []
    seqs = {}
    for q in (1, 3, 5, 7, 9):
        for n in range(1, lim[q] + 1):
            t = time.time()
            f, nt, l, s_ = run(q, n)
            seqs.setdefault(q, []).append((nt, l, s_))
            if f: allf.append((q, n, f))
    for q in seqs:
        print('q', q, '#AP', [t[0] for t in seqs[q]])
        print('q', q, 'l  ', [t[1] for t in seqs[q]])
        print('q', q, 's  ', [t[2] for t in seqs[q]])
    print('FAILURES:', allf)
