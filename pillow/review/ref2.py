# Kasteleyn identity, Thm 4.3, kernel dims, Lemma 5.2 distinctness, Lemma 6.1 pieces, Lemma 6.2, Section 8
import sys, cmath, math
import numpy as np
from itertools import combinations
from mpmath import mp, mpf, mpc, exp, pi, nint, fabs, matrix, sqrt
from ref1 import region, classes, tiling_poly
mp.dps=50

def build(n):
    cells=region(n)
    P=sorted(c for c in cells if (c[0]+c[1]-n)%2==0)
    Q=sorted(c for c in cells if (c[0]+c[1]-n)%2!=0)
    return cells,P,Q

def Mmat(n,t,P,Q):
    pi_={c:i for i,c in enumerate(P)}
    M=np.zeros((len(Q),len(P)),dtype=complex)
    for i,(x,y) in enumerate(Q):
        for d in (1,-1):
            if (x+d,y) in pi_: M[i,pi_[(x+d,y)]]=1
            if (x,y+d) in pi_: M[i,pi_[(x,y+d)]]=1j*t
    return M

def kernel_data(n,T,sign):
    N=n+3
    z=lambda a: exp(2j*pi*mpf(a)/N)
    S=sum(z(a) for a in T); sig=sum(T)
    rho=-S/(z(sig)*S.conjugate())
    w=[rho*z(a) for a in T]
    Th=sqrt(-rho**3*z(sig))*sign
    mu=-Th/(rho*S)
    d=(w[1]-w[2],w[2]-w[0],w[0]-w[1])
    G=lambda M: sum(d[j]*w[j]**M for j in range(3))
    F=lambda x,y: Th**y*G((x-3*y+n+6)//2)
    return S,rho,w,Th,mu,G,F

print("== Kasteleyn: det M(t) / Z(t) constant of modulus 1 ==")
for n in range(1,8):
    cells,P,Q=build(n)
    assert len(P)==len(Q)
    assert len(P)==(n*(n+2)//2 if n%2==0 else (n+1)**2//2)
    Z=tiling_poly(cells)
    cs=[]
    for t in (0.0,0.3,1.0,1.7,0.5+0.4j):
        det=np.linalg.det(Mmat(n,t,P,Q)); zt=sum(c*t**k for k,c in enumerate(Z))
        cs.append(det/zt)
    print(n,"c values",np.round(cs,8))

print("== Thm 4.3 residual, kernel dim vs g_r, distinct Theta ==")
for n in range(1,13):
    N=n+3
    cells,P,Q=build(n)
    cl=classes(N)
    maxres=0; minnorm=1e9
    groups={}
    for T in cl:
        z=lambda a: exp(2j*pi*mpf(a)/N)
        S=sum(z(a) for a in T)
        if abs(S)<mpf(10)**-30: continue
        for sign in (1,-1):
            S,rho,w,Th,mu,G,F=kernel_data(n,T,sign)
            assert abs(mu.imag)<mpf(10)**-40 and abs(abs(mu)-1/abs(S))<mpf(10)**-40
            assert abs(G(0))+abs(G(1))+abs(G(N))+abs(G(N+1))<mpf(10)**-40
            phi={c:F(*c) for c in P}
            nrm=max(abs(v) for v in phi.values()); minnorm=min(minnorm,float(nrm))
            for (x,y) in Q:
                r=phi.get((x+1,y),0)+phi.get((x-1,y),0)+mu*(phi.get((x,y+1),0)+phi.get((x,y-1),0))
                maxres=max(maxres,float(abs(r)/nrm))
            key=(round(float(abs(S)),12), 1 if mu.real>0 else -1)
            groups.setdefault(key,[]).append((T,Th,phi))
    # kernel dims and independence
    bad=0; maxg=0; mindTh=1e9
    for (r,sg),lst in groups.items():
        g=len(lst); maxg=max(maxg,g)
        for a in range(g):
            for b in range(a+1,g):
                mindTh=min(mindTh,float(abs(lst[a][1]-lst[b][1])))
        V=np.array([[complex(phi[c]) for c in P] for (_,_,phi) in lst])
        rk=np.linalg.matrix_rank(V,tol=1e-9)
        t0=sg/r/1j   # i t0 = mu = sg/r
        sv=np.linalg.svd(Mmat(n,t0,P,Q),compute_uv=False)
        kd=int(np.sum(sv<1e-8))
        if rk!=g or kd!=g: bad+=1; print("   n",n,"r",r,"g",g,"rank phi",rk,"kernel dim",kd)
    print(n,"classes",len(cl),"max residual %.1e"%maxres,"min|phi|max %.2e"%minnorm,"max g_r",maxg,"min|Theta_i-Theta_k| %.3e"%mindTh,"bad groups",bad)
