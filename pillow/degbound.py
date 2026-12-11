from pillow import cells
def bound(n):
    cs=cells(n)
    from collections import defaultdict
    d=defaultdict(int)
    for (x,y) in cs:
        d[x]+= 1 if (x+y)%2==0 else -1
    f=0; tot=0; prof=[]
    for x in range(-n,n):
        f+=d[x]; tot+=abs(f); prof.append(f)
    return len(cs)//2 - tot, prof, [d[x] for x in range(-n,n)]
bad=0
for n in range(1,301):
    b,prof,d=bound(n)
    if b!=2*((n+1)*(n+2)//6): bad+=1; print("MISMATCH",n,b,2*((n+1)*(n+2)//6))
    if n<=12: print(n,b,"imbalance",d,"flow",prof)
print("mismatches:",bad)
