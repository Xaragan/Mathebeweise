# exact Kasteleyn-free check for n=10,11: permanent-free count via integer determinant is avoided;
# use same DP as audit.py but counting only.
import sys
sys.setrecursionlimit(100000)
def my_region(n):
    cells=set(); j=0
    while True:
        lo=-n+3*j; hi=n-1-j
        if lo>hi: break
        for x in range(lo,hi+1):
            cells.add((x,1+j)); cells.add((-1-x,-j))
        j+=1
    return cells
def count(cells):
    order=sorted(cells,key=lambda c:(c[1],c[0])); idx={c:i for i,c in enumerate(order)}; N=len(order)
    right=[idx.get((x+1,y),-1) for x,y in order]; up=[idx.get((x,y+1),-1) for x,y in order]
    cur={0:1}  # mask relative to position i: bit k = cell i+k covered
    for i in range(N):
        nxt={}
        for m,v in cur.items():
            if m&1:
                nxt[m>>1]=nxt.get(m>>1,0)+v; continue
            r=right[i]
            if r>=0 and not (m>>(r-i))&1:
                k=(m|(1<<(r-i)))>>1; nxt[k]=nxt.get(k,0)+v
            u=up[i]
            if u>=0 and not (m>>(u-i))&1:
                k=(m|(1<<(u-i)))>>1; nxt[k]=nxt.get(k,0)+v
        cur=nxt
    return cur.get(0,0)
for n in range(12): print(n,count(my_region(n)),flush=True)
