"""Numerical check of the Lean interface for the Kasteleyn part:
 (K1) det(wt(q_i,p_j)) = permanent(swt)  for sorted enumerations
 (K2) swt = gamma(q)gamma(p) * (1 or X) on adjacent pairs of the pillow."""
import itertools, cmath, sys
import numpy as np
from pillow import cells
lvl=lambda c:c[0]+c[1]; mm=lambda c:c[0]-3*c[1]+2
def wt(a,b,t):
    if b in ((a[0]+1,a[1]),(a[0]-1,a[1])): return 1
    if b in ((a[0],a[1]+1),(a[0],a[1]-1)): return 1j*t
    return 0
def perm(M):
    n=len(M); tot=0
    for s in itertools.permutations(range(n)):
        pr=1
        for i in range(n):
            pr*=M[s[i]][i]
            if pr==0: break
        tot+=pr
    return tot
def run(R,par,t=0.7):
    Q=sorted([c for c in R if (lvl(c)-par)%2==1], key=lambda c:(lvl(c),-mm(c)))
    P=sorted([c for c in R if (lvl(c)-par)%2==0], key=lambda c:(lvl(c),mm(c)))
    if len(P)!=len(Q): return None
    rQ=lambda y:sum(1 for z in Q if lvl(z)==lvl(y) and mm(y)<mm(z))
    rP=lambda y:sum(1 for z in P if lvl(z)==lvl(y) and mm(z)<mm(y))
    A=[[wt(q,p,t) for p in P] for q in Q]
    S=[[(-1)**(rQ(q) if lvl(p)<lvl(q) else rP(p))*wt(q,p,t) for p in P] for q in Q]
    return np.linalg.det(np.array(A,dtype=complex)) if P else 1, perm(S), P, Q, rQ, rP
ok=True
# pillows
for n in range(1,4):
    R=cells(n); d,pm,P,Q,rQ,rP=run(R,n)
    ok&=abs(d-pm)<1e-8
    ys={}
    for c in R: ys.setdefault(lvl(c),[]).append(c[1])
    def yext(s): return max(ys[s]) if (s-n)%2==0 else min(ys[s])
    g={-n:1}
    for s in range(-n+1,n+1): g[s]=g[s-1]*(-1)**(yext(s)%2)
    gam=lambda c: g[lvl(c)]*(-1j)**(c[1]%4)
    for q in Q:
        for p in P:
            w=wt(q,p,1.0)
            if w!=0:
                s=(-1)**(rQ(q) if lvl(p)<lvl(q) else rP(p))*w
                ok&=abs(s-gam(q)*gam(p))<1e-9
    print(n,d,pm)
# random regions incl. holes
import random
random.seed(1)
for trial in range(300):
    R=set((random.randint(0,3),random.randint(0,3)) for _ in range(random.randint(2,10)))
    r=run(sorted(R),0)
    if r is None: continue
    ok&=abs(r[0]-r[1])<1e-8
print("ALL OK" if ok else "FAILURE")
