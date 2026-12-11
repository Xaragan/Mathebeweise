import sys
import numpy as np
from scipy.optimize import linprog
from pillow import cells, rows
def dual(n):
    cs=cells(n); S=set(cs); idx={c:i for i,c in enumerate(cs)}
    A=[];b=[]
    for (x,y) in cs:
        if (x+y)%2==0:
            for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                c=(x+dx,y+dy)
                if c in S:
                    row=np.zeros(len(cs)); row[idx[(x,y)]]=-1; row[idx[c]]=-1
                    A.append(row); b.append(-1 if dy else 0)
    res=linprog(np.ones(len(cs)),A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*len(cs),method="highs")
    return res, cs, idx
for n in map(int,sys.argv[1:]):
    res,cs,idx=dual(n)
    print("n=%d  LP max verticals=%.3f   2*floor((n+1)(n+2)/6)=%d"%(n,res.fun,2*((n+1)*(n+2)//6)))
    if n<=8:
        for (y,a,b) in rows(n):
            print("  y=%2d "%y + " "*(4*(a+n)) + "".join("%4.1f"%res.x[idx[(x,y)]] for x in range(a,b+1)))
