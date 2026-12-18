"""Physical two-block crops that also remove LITA's calibration coordinates."""
from lita_multi_cut import P,ref
from construct import square_terms
from collections import Counter
import itertools,sys,json
def raw(n,k,choice='start'):
    d=n//2
    deleted=set()
    I=list(range(k)) if choice=='start' else list(range(2,2+k))
    assert I[-1]<d
    coords={i+q*d for i in I for q in (0,1)}
    T=16*d*(d+1)*(d-1)//6;off=T+12*d*(d-1)-6
    end=off+26*d
    M=Counter();N=0;total=0
    for j,row in enumerate(square_terms(ref,n)):
        total+=1
        Y=[row[0][0],row[2][0]]
        kill=not any(i//n not in coords for i in Y[0]) or not any(i%n not in coords for i in Y[1])
        tt=('triangle' if j<T else 'edge' if j<off else 'boundary' if j<end else 'center')
        if kill:M[tt]+=1
        else:N+=1
    return dict(n=n,k=k,rk=N,source_rk=total,eliminated=dict(M))
for n in (16,20,24,28,32,36):
    for k in (2,3,4,5):
        if k+2<n//2:
            x=raw(n,k);y=raw(n,k,'offset')
            print(x,y['rk'],flush=True)
