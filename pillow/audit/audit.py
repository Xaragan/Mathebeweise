# Independent audit script: region built from OEIS A112833 verbal description.
import sys, itertools, cmath, math
from fractions import Fraction
OEIS=[1,2,5,20,117,1024,13357,259920,7539421,326177280,21040987113,2024032315968]

def my_region(n):
    # central band: 2 rows x 2n squares. rows 0 and 1, x = -n..n-1.
    # upper half: going up one row, left boundary steps in by 3 ("steps up: 3 horizontal per 1 vertical"),
    # right boundary steps in by 1 ("steps down: 1 horizontal per 1 vertical").
    # lower half = 180-degree rotation of upper half about band centre.
    cells=set()
    j=0
    while True:
        lo=-n+3*j; hi=n-1-j
        if lo>hi: break
        for x in range(lo,hi+1):
            cells.add((x,1+j))
            cells.add((-1-x,-j))   # rotation (x,y)->(-1-x,1-y)
        j+=1
    return cells

def count_poly(cells):
    """tiling generating polynomial in t (t per vertical domino), by backtracking w/ memo on frozenset remainder
       implemented as row-major profile DP."""
    if not cells: return {0:1}
    order=sorted(cells,key=lambda c:(c[1],c[0]))
    idx={c:i for i,c in enumerate(order)}
    from functools import lru_cache
    sys.setrecursionlimit(100000)
    N=len(order)
    # state: i = first index possibly uncovered, covered = frozenset of indices > i already covered
    memo={}
    def go(i,cov):
        while i<N and i in cov:
            cov=cov-{i}; i+=1
        if i==N: return {0:1}
        key=(i,cov)
        if key in memo: return memo[key]
        x,y=order[i]; res={}
        r=(x+1,y)
        if r in idx and idx[r] not in cov:
            for k,v in go(i+1,cov|{idx[r]}).items(): res[k]=res.get(k,0)+v
        u=(x,y+1)
        if u in idx and idx[u] not in cov:
            for k,v in go(i+1,cov|{idx[u]}).items(): res[k+1]=res.get(k+1,0)+v
        memo[key]=res
        return res
    return go(0,frozenset())

def lean_cells(path):
    d={}
    for line in open(path,encoding='utf-8',errors='replace'):
        if line.startswith('R '):
            p=line.split()
            d[int(p[1])]=set(tuple(map(int,s.split(','))) for s in p[2:])
    return d

L=lean_cells('audit1.out')
polys={}
for n in range(0,12):
    R=my_region(n)
    same = (L[n]==R) if n in L else None
    if n<=9:
        P=count_poly(R); polys[n]=P
        tot=sum(P.values())
        print(n,len(R),'lean-region-equal:',same,'count',tot,'OEIS ok:',tot==OEIS[n])
    else:
        print(n,len(R),'lean-region-equal:',same)

# product formula test, strictly following Lean defs
def polmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
for n in range(0,6):
    N=n+3
    P=polys[n]; Z=[P.get(k,0) for k in range(max(P)+1)]
    lhs=[1]
    for _ in range(N): lhs=polmul(lhs,Z)
    zeta=cmath.exp(2*math.pi*1j/N)
    rhs=[1]
    for T in itertools.combinations(range(N),3):
        S=sum(zeta**a for a in T); S2=sum((1/zeta)**a for a in T)
        rhs=polmul(rhs,[1,0,S*S2])
    m=max(len(lhs),len(rhs)); lhs+= [0]*(m-len(lhs)); rhs+=[0]*(m-len(rhs))
    err=max(abs(a-b)/max(1,abs(a)) for a,b in zip(lhs,rhs))
    print('product_formula n=%d Z=%s max rel err=%.2e'%(n,Z,err))
    # swapped orientation (sanity: would the formula also hold with horizontal counted?)
# Tong check on OEIS data
for m in range(12):
    for n in range(12):
        if (n+3)%(m+3)==0: assert OEIS[n]%OEIS[m]==0,(m,n)
# Propp check
small=[1,2,5,5,13,16,37,45,109,130,313,377]
for n in range(12):
    q,r=divmod(OEIS[n],small[n]); assert r==0 and math.isqrt(q)**2==q,(n)
print('tong/propp consistent with OEIS data for n<12')
