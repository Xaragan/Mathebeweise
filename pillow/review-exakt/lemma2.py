# Lemma 2.1, 2.2, 2.3 exactly; degenerate (q,r) with gcd(chi_r(mu), chi_r(-mu)) != 1; the q=5,n=7 remarks of Section 8.
from common import *
from flint import fmpz_poly


def flip(p):
    return fmpz_poly([(-1) ** j * int(c) for j, c in enumerate(p.coeffs())])


def minors(q, r):
    Qf, Pf, B = Bmat(q, r)
    out = []
    for skip in range(len(Qf)):
        rows = [a for i, a in enumerate(Qf) if i != skip]
        A0 = [[B.get((a, b), (0, 0))[0] for b in Pf] for a in rows]
        A1 = [[B.get((a, b), (0, 0))[1] for b in Pf] for a in rows]
        out.append(interp_det(len(Pf), A0, A1))
    return Qf, out


tot = bad = 0
degen = []
for q in (1, 3, 5, 7, 9, 11, 13):
    for r in range(1, 27):
        pi = (-1) ** (r + 1)
        ch = chi(q, r)
        Qf, ms = minors(q, r)
        ok = abs(int(ch(0))) == 1
        ok &= all(m % ch == 0 for m in ms)                       # Lemma 2.3
        ok &= any(m != 0 for m in ms)
        # left kernel c(m') = (-1)^idx * minor;  Lemma 2.2: c(-m') = -pi c(m')
        c = {a: (-1) ** i * ms[i] for i, a in enumerate(Qf)}
        ok &= all(c[-a] == -pi * c[a] for a in Qf)
        # c really is in the left kernel
        _, Pf, B = Bmat(q, r)
        for b in Pf:
            acc = fmpz_poly([0])
            for a in Qf:
                e = B.get((a, b))
                if e: acc += c[a] * fmpz_poly([e[0], e[1]])
            ok &= (acc == 0)
        g = ch.gcd(flip(ch))
        if g.degree() > 0:
            degen.append((q, r, r - (q + 1) // 2 + 1, str(g)))
        tot += 1
        if not ok:
            bad += 1; print("FAIL", q, r)
print("Lemma 2.1/2.2/2.3: cases %d, failures %d" % (tot, bad))
print("(q, r, n, gcd(chi(mu),chi(-mu))) nontrivial:", degen)

# Section 8 remark q=5, n=7
q, n = 5, 7; r = 9
ch = chi(q, r)
print("chi_9 (q=5) factors:", ch.factor())
Qf, ms = minors(q, r)
g = ms[0]
for m in ms[1:]: g = g.gcd(m)
print("gcd of maximal minors:", g.factor())
bl = sym_blocks(q, n)
Dp, Dm = interp_det(*bl[1]), interp_det(*bl[-1])
G = Dp.gcd(Dm)
print("gcd(D+,D-):", G.factor())
print("G(i):", poly_at_i(G), " S+(i):", poly_at_i(Dp // G), " |D+(i)|^2:", sum(x * x for x in poly_at_i(Dp)))
