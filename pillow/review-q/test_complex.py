"""Complex-number check (A = C, k = 1) of Lemma 3.3 / 4.1 / 4.2 / 5.2 at numerical roots of D."""
import mpmath as mp
from rlib import *
from test_lemmas import Ctx

mp.mp.dps = 60
TOL = mp.mpf(10) ** (-30)


def kernel(rows, ncols):
    A = mp.matrix(rows)
    U, S, V = mp.svd_c(A, full_matrices=True)
    r = sum(1 for i in range(len(S)) if abs(S[i]) > TOL)
    return [[mp.conj(V[i, j]) for j in range(ncols)] for i in range(r, ncols)]


def run(q, n):
    h = (q + 1) // 2
    cells, P, Q = pq_cells(q, n)
    D = det_bareiss(M_matrix(P, Q))
    sqf = D // D.gcd(D.derivative())
    co = [int(c) for c in sqf.coeffs()][::-1]
    roots = mp.polyroots(co, maxsteps=2000, extraprec=2000)
    Psm = [sm(*c, q) for c in P]; Qsm = [sm(*c, q) for c in Q]
    ent = M_entries(P, Q)
    K = (n - 1) // h + 1
    worst = 0; ncase = 0; bad = []
    for mu0 in roots:
        C = Ctx(q, n, lambda v: v * mu0, mp.mpc(0))
        rows = [[mp.mpc(0)] * len(P) for _ in Q]
        for (i, j), kind in ent.items():
            rows[i][j] = mp.mpc(1) if kind == 'h' else mu0
        basis = kernel(rows, len(P))
        d = len(basis)
        if d == 0:
            bad.append(('no kernel', mu0)); continue
        send = n + 2 * h * (K + 3) + 3
        def plus(phi):
            return C.extend({c: v for c, v in phi.items() if c[0] == -n}, -n, send)
        Rf = lambda phi: {(-s, -m): v for (s, m), v in phi.items()}
        Tp = lambda phi: (lambda e: {c: e[(c[0] + 2 * h, c[1])] for c in Psm})(plus(phi))
        Tm_ = lambda phi: Rf(Tp(Rf(phi)))
        err = mp.mpf(0)
        funs = [{Psm[i]: v[i] for i in range(len(P))} for v in basis]
        scale = lambda e: max(abs(x) for x in e.values())
        for phi in funs:
            e = plus(phi)
            sc = scale(e)
            err = max(err, max(abs(e[c] - phi[c]) for c in Psm))
            for s in range(-n + 1, send - 2, 2):
                for m in C.Qlayer(s):
                    err = max(err, abs(C.star(e, s, m)) / sc)       # Lemma 3.3
            back = Tm_(Tp(phi))
            err = max(err, max(abs(back[c] - phi[c]) for c in Psm))  # Lemma 4.1
            back = Tp(Tm_(phi))
            err = max(err, max(abs(back[c] - phi[c]) for c in Psm))
        # matrices of T and R on E (least squares coordinates via Gram matrix)
        Bm = mp.matrix([[phi[c] for phi in funs] for c in Psm])    # |P| x d
        BH = Bm.H
        Gi = (BH * Bm) ** -1
        def coords(f):
            return Gi * (BH * mp.matrix([f[c] for c in Psm]))
        Tmat = mp.matrix(d, d); Rmat = mp.matrix(d, d)
        for j, phi in enumerate(funs):
            ct = coords(Tp(phi)); cr = coords(Rf(phi))
            for i in range(d):
                Tmat[i, j] = ct[i]; Rmat[i, j] = cr[i]
        I = mp.eye(d)
        err = max(err, mp.mnorm(Rmat * Tmat * Rmat * Tmat - I, 1))
        def nul(A):
            S = mp.svd_c(A, compute_uv=False)
            return sum(1 for i in range(len(S)) if abs(S[i]) < mp.mpf(10) ** (-15))
        dp, dm = nul(Rmat - I), nul(Rmat + I)
        k1, k2 = nul(Tmat - I), nul(Tmat + I)
        ev = mp.eig(Tmat, left=False, right=False)
        ev = ev[0] if isinstance(ev, tuple) else ev
        if abs(dp - dm) > k1 + k2:
            bad.append(('5.2', mu0, dp, dm, k1, k2))
        worst = max(worst, err); ncase += 1
        if err > mp.mpf(10) ** (-20):
            bad.append(('err', mu0, err))
        maxdev = max(abs(abs(x) - 1) for x in ev)
        run.evdev = max(getattr(run, 'evdev', 0), maxdev)
    return ncase, worst, bad


if __name__ == '__main__':
    for q in (1, 3, 5, 7):
        for n in range(1, {1: 5, 3: 6, 5: 7, 7: 7}[q] + 1):
            nc, w, bad = run(q, n)
            print(f"q={q} n={n}: {nc} roots, max error {mp.nstr(w, 3)}, problems: {bad}", flush=True)
    print('max | |eigenvalue of T| - 1 | over all roots:', mp.nstr(run.evdev, 5))
