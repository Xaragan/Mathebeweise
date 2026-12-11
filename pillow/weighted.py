"""Generating polynomial of pillow tilings by number of vertical dominoes, vs prod (1+t^2 |S|^2)^(1/6)."""
import sys, math, cmath
import numpy as np
import sympy as sp
from pillow import cells, bareiss_det

def Zpoly(n):
    cs = cells(n); S=set(cs)
    black=[c for c in cs if (c[0]+c[1])%2==0]; white=[c for c in cs if (c[0]+c[1])%2==1]
    wi={c:i for i,c in enumerate(white)}
    deg=len(black)
    pts=[]
    for tv in range(deg+1):
        M=[[0]*len(white) for _ in black]
        for i,(x,y) in enumerate(black):
            for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                c=(x+dx,y+dy)
                if c in S:
                    M[i][wi[c]] = 1 if dy==0 else tv*(-1 if x%2 else 1)
        pts.append((tv,abs(bareiss_det(M))))
    t=sp.symbols('t')
    return sp.Poly(sp.interpolate(pts,t),t)

def prodpoly(n):
    N=n+3
    # log of prod over (a,b) of (1+T*(F-1))^(1/6), expand as polynomial in T=t^2 numerically via roots
    c=lambda k: 2*math.cos(2*math.pi*k/N)
    vals=[]
    for a in range(1,N):
        for b in range(1,N):
            if (a+b)%N: vals.append(3+c(a)+c(b)+c(a+b))
    vals.sort()
    # each value should appear with multiplicity multiple of 6 (or handle fractional): take every 6th
    return vals

if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        Z=Zpoly(n)
        print("n=%d Z(t)=%s"%(n,Z.as_expr()))
        vals=prodpoly(n)
        print("  #vals=%d"%len(vals), " (N-1)(N-2)/6=%.3f"%((n+2)*(n+1)/6))
        # compare: roots of Z in T=t^2: -1/|S|^2
        T=sp.symbols('T')
        ZT=sp.Poly(Z.as_expr().subs(sp.symbols('t'),sp.sqrt(T)),T)
        r=sorted([-1/complex(x).real for x in np.roots([float(c) for c in ZT.all_coeffs()]) if abs(x)>1e-12])
        print("  |S|^2 from Z roots:",np.round(r,5))
        print("  |S|^2 from formula (all, 6x):",np.round(vals,5))
