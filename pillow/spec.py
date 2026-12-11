import sys, math, itertools
import numpy as np
from pillow import kasteleyn
np.set_printoptions(linewidth=200, precision=5, suppress=True)
def Fvals(N):
    c=lambda k: 2*math.cos(2*math.pi*k/N)
    out=[]
    for a in range(1,N):
        for b in range(1,N):
            if (a+b)%N: out.append(4+c(a)+c(b)+c(a+b))
    return sorted(out)
for n in map(int, sys.argv[1:]):
    M,b,w=kasteleyn(n)
    K=np.array(M,dtype=float)
    sv=np.linalg.svd(K,compute_uv=False)**2
    print("n=%d size=%d"%(n,len(b)))
    print(" KK^T eig:", np.sort(sv))
    F=Fvals(n+3)
    print(" F (each 6x or so):", np.array(F[::1]))
