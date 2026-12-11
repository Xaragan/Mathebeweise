"""Exact check of  Z_n(t) = prod_T (1 + t^2 |S_T|^2),  T over 3-subsets of Z_N mod rotation, N=n+3."""
import sys, itertools
import sympy as sp
from mpmath import mp, mpf, mpc, exp, pi, polyroots
from weighted import Zpoly
mp.dps = 120

def classes(N):
    seen=set(); out=[]
    for T in itertools.combinations(range(N),3):
        key=min(tuple(sorted((a+s)%N for a in T)) for s in range(N))
        if key not in seen:
            seen.add(key); out.append(key)
    return out

def prod_poly(n):
    N=n+3
    z=exp(2j*pi/N)
    coeffs=[mpf(1)]          # polynomial in u=t^2, ascending
    for T in classes(N):
        S=sum(z**a for a in T)
        r2=abs(S)**2
        new=[mpf(0)]*(len(coeffs)+1)
        for i,c in enumerate(coeffs):
            new[i]+=c; new[i+1]+=c*r2
        coeffs=new
    ints=[int(mp.nint(c)) for c in coeffs]
    err=max(abs(c-i) for c,i in zip(coeffs,ints))
    while ints and ints[-1]==0: ints.pop()
    return ints, err

t=sp.symbols('t')
ok=True
for n in range(1, int(sys.argv[1])+1):
    Z=Zpoly(n)
    zc=[int(Z.coeff_monomial(t**(2*k))) for k in range(Z.degree()//2+1)]
    odd=any(Z.coeff_monomial(t**(2*k+1))!=0 for k in range(Z.degree()//2+1))
    pc,err=prod_poly(n)
    same=(zc==pc) and not odd
    ok&=same
    print("n=%2d deg=%3d  2*floor((n+1)(n+2)/6)=%3d  identical=%s  rounding err=%.1e  Z(1)=%d"%(n,Z.degree(),2*((n+1)*(n+2)//6),same,float(err),sum(zc)))
print("ALL OK" if ok else "FAILURE")
