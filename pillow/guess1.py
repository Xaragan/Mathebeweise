import cmath, math, itertools
L=[1,1,1,2,3,8,19,76,263,1584,8199,73272,566401,7555072,87000289,1730799376,29728075177]
for n in range(1,17):
    N=n+3
    z=cmath.exp(2j*math.pi/N)
    prods={}
    trip=[t for t in itertools.combinations(range(1,N),3) if sum(t)%N==0]
    def pr(f):
        p=1.0
        for t in trip:
            S=sum(z**a for a in t)
            p*=f(S)
        return p
    a=pr(lambda S:1+abs(S)**2)
    b=pr(lambda S:abs(1-1j*S))
    c=pr(lambda S:abs(S)**2)
    print(n,N,len(trip),"l=%d l^2=%d"%(L[n],L[n]**2)," prod(1+|S|^2)=%.4f sqrt=%.4f"%(a,math.sqrt(a))," prod|1-iS|=%.4f"%b, " prod|S|^2=%.4f"%c)
