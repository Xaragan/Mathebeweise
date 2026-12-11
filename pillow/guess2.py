import math
from pillow import A112833
for n in range(1,19):
    N=n+3
    c=lambda k: 2*math.cos(2*math.pi*k/N)
    lg=0.0
    for a in range(1,N):
        for b in range(1,N):
            if (a+b)%N==0: continue
            lg+=math.log(4+c(a)+c(b)+c(a+b))
    val=math.exp(lg/6)
    print(n,N,"formula=%.6f"%val,"AP=%d"%A112833[n],"ratio=%.9f"%(val/A112833[n]))
