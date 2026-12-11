# Independent referee checks (a),(b),(d): region, tiling polynomial by profile DP (no determinants)
import sys
from mpmath import mp, mpf, mpc, exp, pi, nint, fabs
from itertools import combinations
mp.dps = 80

def region(n):
    cells=set()
    j=0
    while True:
        lo,hi=-n+3*j, n-1-j
        if lo>hi: break
        for x in range(lo,hi+1): cells.add((x,1+j))
        j+=1
    j=0
    while True:
        lo,hi=-n+j, n-1-3*j
        if lo>hi: break
        for x in range(lo,hi+1): cells.add((x,-j))
        j+=1
    return cells

def padd(p,q):
    if len(p)<len(q): p,q=q,p
    r=list(p)
    for i,c in enumerate(q): r[i]+=c
    return r

def tiling_poly(cells):
    """Z(t)=sum t^{#vertical}; frontier DP over cells sorted column-major."""
    order=sorted(cells)  # by x then y
    states={frozenset():[1]}
    for c in order:
        x,y=c
        new={}
        def put(s,p):
            if s in new: new[s]=padd(new[s],p)
            else: new[s]=p
        for s,p in states.items():
            if c in s:
                put(s-{c},p); continue
            up=(x,y+1)
            if up in cells and up not in s:
                put(s|{up},[0]+p)
            r=(x+1,y)
            if r in cells:   # r cannot be in s already (only reachable from c)
                assert r not in s
                put(s|{r},p)
        states=new
    return states.get(frozenset(),[0])

def classes(N):
    seen=set(); out=[]
    for T in combinations(range(N),3):
        if T in seen: continue
        orb={tuple(sorted((a+r)%N for a in T)) for r in range(N)}
        seen|=orb; out.append(T)
    return out

def product_poly(n):
    N=n+3
    z=[exp(2j*pi*mpf(a)/N) for a in range(N)]
    poly=[mpf(1)]
    for T in classes(N):
        S=z[T[0]]+z[T[1]]+z[T[2]]
        r2=abs(S)**2
        new=[mpf(0)]*(len(poly)+1)
        for i,c in enumerate(poly):
            new[i]+=c; new[i+1]+=c*r2
        poly=new
    return poly  # in u=t^2

A112833=[1, 2, 5, 20, 117, 1024, 13357, 259920, 7539421, 326177280, 21040987113]
if __name__=="__main__":
    nmax=int(sys.argv[1]) if len(sys.argv)>1 else 10
    for n in range(1,nmax+1):
        cells=region(n)
        # Lemma 2.1
        box=set((x,y) for x in range(-3*n-5,3*n+6) for y in range(-n-5,n+6) if abs(x+y)<=n and abs(x-3*y+2)<=n+1)
        assert box==cells, "Lemma 2.1 fails"
        Z=tiling_poly(cells)
        tot=sum(Z)
        okA = (n>=len(A112833)) or tot==A112833[n]
        assert all(Z[i]==0 for i in range(1,len(Z),2))
        Zu=Z[0::2]
        while Zu and Zu[-1]==0: Zu.pop()
        P=product_poly(n)
        # trim near-zero top coeffs (classes with S=0)
        Pr=[int(nint(c)) for c in P]; err=max(fabs(c-nint(c)) for c in P)
        while Pr and Pr[-1]==0: Pr.pop()
        omega=(n+1)*(n+2)//6
        print(n,"cells",len(cells),"tilings",tot,"A112833 ok" if okA else "A112833 MISMATCH",
              "| Thm1 exact:",Pr==Zu,"maxerr %.1e"%float(err),"| maxvert",2*(len(Zu)-1),"2omega",2*omega, flush=True)
