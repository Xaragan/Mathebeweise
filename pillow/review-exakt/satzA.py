# Satz A / Folgerung A as exact polynomial identities.  usage: python satzA.py q nmax
import sys, time
from common import *
from flint import fmpz_poly

OEIS_S5 = [1,2,5,13,13,29,34,100,130,305,361,881,1145,2906,3557,8669,10693,26893,33680,83360,102800]
OEIS_L5 = [1,1,1,1,2,3,7,12,35,87,348,1107,5518,22464]


def flip(p):
    return fmpz_poly([(-1) ** j * int(c) for j, c in enumerate(p.coeffs())])


def run(q, nmax, nmin=0):
    h = (q + 1) // 2
    fails = 0
    for n in range(nmin, nmax + 1):
        t0 = time.time()
        r = n + h - 1
        pi = (-1) ** (r + 1)
        ch = chi(q, r)
        if n >= 1:
            blocks = sym_blocks(q, n)
            D = {s: interp_det(*blocks[s]) for s in (1, -1)}
        else:
            D = {1: fmpz_poly([1]), -1: fmpz_poly([1])}
        Dpi, Dmpi = D[pi], D[-pi]
        ok = True
        msgs = []
        # chi(0) = +-1
        if abs(int(ch(0))) != 1: ok = False; msgs.append("chi(0)")
        if ch.degree() > (r + 1) // 2: ok = False; msgs.append("deg chi")
        Lq, rem = divmod(Dpi, ch)
        if rem != 0: ok = False; msgs.append("chi does not divide D_pi")
        if Lq * ch != Dpi: ok = False; msgs.append("L not integral")
        if flip(Lq) != Lq: ok = False; msgs.append("L not even")
        # D_{-pi}(mu) = +- D_pi(-mu)
        if Dmpi != flip(Dpi) and Dmpi != -flip(Dpi): ok = False; msgs.append("D_-pi != +-D_pi(-mu)")
        # other block: is chi | D_{-pi}? (information only)
        other = (Dmpi % ch == 0) if ch.degree() > 0 else True
        a, b = poly_at_i(Dpi)
        Lre, Lim = poly_at_i(Lq)
        c, d = poly_at_i(ch)
        if Lim != 0: ok = False; msgs.append("L(i) not in Z")
        l = abs(Lre); s = c * c + d * d
        AP = a * a + b * b
        if AP != l * l * s: ok = False; msgs.append("AP != l^2 s")
        if l == 0 or a % l or b % l: ok = False; msgs.append("l | a,b")
        if s > 4 ** r: ok = False; msgs.append("bound")
        if s == 0: ok = False; msgs.append("s=0")
        brute = ""
        if 1 <= n and len(cells(q, n)) <= 44:
            ct = count_tilings(q, n)
            brute = "brute=%s" % ("OK" if ct == AP else "MISMATCH %d" % ct)
            if ct != AP: ok = False
        oe = ""
        if q == 5:
            if n < len(OEIS_S5):
                oe += " s_oeis=%s" % ("OK" if OEIS_S5[n] == s else "MISMATCH")
                if OEIS_S5[n] != s: ok = False
            if n < len(OEIS_L5):
                oe += " l_oeis=%s" % ("OK" if OEIS_L5[n] == l else "MISMATCH")
                if OEIS_L5[n] != l: ok = False
        if not ok: fails += 1
        print("q=%d n=%d r=%d pi=%+d size=%d degD=%d degchi=%d degL=%d l=%d s=%d %s%s chi|D_-pi:%s %s %s (%.1fs)" % (
            q, n, r, pi, Dpi.degree() if n else 0, Dpi.degree(), ch.degree(), Lq.degree(),
            l if l < 10**12 else -1, s, brute, oe, other, "OK" if ok else "FAIL", ";".join(msgs), time.time() - t0), flush=True)
    print("q=%d: n=%d..%d, failures: %d" % (q, nmin, nmax, fails))


if __name__ == "__main__":
    q = int(sys.argv[1]); nmax = int(sys.argv[2])
    nmin = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(q, nmax, nmin)
