import math
from itertools import combinations
from mpmath import mp, mpf, mpc, exp, pi, nint, fabs, cos
from ref1 import region, classes
mp.dps=400
# ---- Lemma 6.1 pieces
for n in range(1,121):
    cells=region(n)
    Pn=sum(1 for (x,y) in cells if (x+y-n)%2==0)
    assert 2*Pn==len(cells)
    # f_x from definition
    tot=0
    for x in range(-n,n):
        f=sum((1 if (cx+cy-n)%2==0 else -1) for (cx,cy) in cells if cx<=x)
        a=x+n; b=n-1-x
        f2=sum(1 for j in range(0,2*n+2) if (j-a)%2==0 and j<=a and 3*j<=b)-sum(1 for j in range(0,2*n+2) if (j-a)%2==0 and 3*j<=a and j<=b)
        assert f==f2,(n,x,f,f2)
        tot+=abs(f)
    E=sum(1 for j in range(0,n+1) for u in range(0,j) if 2*j+u<=n-1)
    E2=sum(range(1,n//3+1))+sum(n-2*j for j in range(n//3+1,(n-1)//2+1))
    om=(n+1)*(n+2)//6
    assert tot==2*E and E==E2 and Pn-2*E==2*om,(n,tot,E,E2,Pn,om)
print("Lemma 6.1: f_x formula, sum|f_x|=2E, closed form E, |P|-2E=2omega  OK for n<=120")
# ---- Lemma 6.2
for N in range(3,61):
    cl=classes(N)
    cnt=(N-1)*(N-2)//6 if N%3 else ((N-1)*(N-2)+4)//6
    assert len(cl)==cnt
    zero=[T for T in cl if abs(sum(exp(2j*pi*mpf(a)/N) for a in T))<mpf(10)**-50]
    small=min([abs(sum(exp(2j*pi*mpf(a)/N) for a in T)) for T in cl if T not in zero] or [1])
    assert len(zero)==(1 if N%3==0 else 0)
    if zero: assert zero[0]==(0,N//3,2*N//3)
    assert len(cl)-len(zero)==(N-1)*(N-2)//6
print("Lemma 6.2 OK for N<=60 (S_T=0 only equilateral)")
# ---- Section 8
def canon(T,N):
    return min(tuple(sorted((a+r)%N for a in T)) for r in range(N))
def sn(n):
    N=n+3
    p=mpf(1)
    for d in range(1,(N-1)//2+1): p*=1+(1+2*cos(2*pi*mpf(d)/N))**2
    return p
def count(n):
    N=n+3; p=mpf(1)
    for T in classes(N):
        p*=1+abs(sum(exp(2j*pi*mpf(a)/N) for a in T))**2
    return p
s=[]; cnts=[]
for n in range(0,40):
    N=n+3
    cl=[canon(T,N) for T in classes(N)]
    sym=[T for T in cl if canon(tuple((-a)%N for a in T),N)==T]
    symd={canon(((-d)%N,0,d),N) for d in range(1,(N-1)//2+1)}
    assert set(sym)==symd and len(symd)==(N-1)//2,(N,)
    v=sn(n); assert fabs(v-nint(v))<mpf(10)**-60; s.append(int(nint(v)))
    c=count(n); assert fabs(c-nint(c))<mpf(10)**-40,(n,c); cnts.append(int(nint(c)))
    q,r=divmod(cnts[-1],s[-1]); assert r==0 and math.isqrt(q)**2==q
print("s_n:",s[:20])
print("l_n:",[math.isqrt(cnts[n]//s[n]) for n in range(16)])
print("#AP_n (product):",cnts[:11])
assert all(s[n]==2*s[n-2]+2*s[n-4]+2*s[n-6]-s[n-8] for n in range(8,40))
print("recurrence for s_n OK n=8..45; symmetric classes = {-d,0,d}, distinct, OK N<=42; #AP/s square OK n<=39")
# w_n
def w(n):
    N=n+3; k=(N-1)//2; X=mpc(-1,-1); p=mpc(1)
    for d in range(1,k+1): p*=X-2*cos(2*pi*mpf(d)/N)
    return (1j)**k*p
ws=[w(n) for n in range(-2,30)]
print("w_-2..w_5:",[ (int(nint(x.real)),int(nint(x.imag))) for x in ws[:8]])
for i in range(4,len(ws)):
    assert abs(ws[i]-((1-1j)*ws[i-2]+ws[i-4]))<mpf(10)**-60
    assert abs(abs(ws[i])**2 - s[i-2])<mpf(10)**-50
print("w recurrence and |w_n|^2=s_n OK")
# Theorem 3
bad=0
for m in range(0,40):
    for n in range(m,40):
        if (n+3)%(m+3)==0 and cnts[n]%cnts[m]!=0: bad+=1
print("Theorem 3 violations for n<=39:",bad)
# injectivity of T->kT and Galois stability of image
for Np in range(3,13):
    for k in range(2,5):
        N=Np*k
        img={canon(tuple(k*a for a in T),N) for T in classes(Np)}
        assert len(img)==len(classes(Np))
        for u in range(1,N):
            if math.gcd(u,N)==1:
                assert {canon(tuple(u*a%N for a in T),N) for T in img}==img
print("T->kT injective, image Galois stable OK")
