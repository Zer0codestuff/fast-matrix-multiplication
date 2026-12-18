from binary312_trade_census import *
from flint import fmpz_mat
import math
def packed(path):
    shape,T,_,_,_=V.read(path)
    assert shape==N
    U=[]
    for wt,*f in T:
        P=[]
        for n,s in zip(D,f):
            a=[0]*n
            for i,x in s:a[i]=x
            g=math.gcd(*a)
            assert g
            P.append(tuple(x//g for x in a))
        U.append(tuple(P))
    return U
for sets in [[0,2],[0,1,2,3,4,5,6]]:
    T=list(dict.fromkeys(t for k in sets for t in packed(files[k])))
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        U=sorted({tuple(x*y for x in p[a]for y in p[b])for p in T})
        rank=fmpz_mat(U).rank()
        print('roots',sets,'axis',h,'columns',len(U),'rank Q',rank,flush=True)
