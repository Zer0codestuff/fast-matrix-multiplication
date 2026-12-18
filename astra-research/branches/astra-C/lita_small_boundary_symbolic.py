"""Check the general C17 identity all the way down to the first admissible d=4."""
from fractions import Fraction
from math import comb
import json,sys
import numpy as np
from lita_multi_cut import square,ref
from construct import primary
from lita_exact_block_rank import normalize,write,BASE
from lita_triangle_bridge import try_bridge,tensor
from collections import Counter

def run(n):
    d=n//2;*_,S=primary(square(ref,n));off=16*comb(d+1,3)+12*d*(d-1)-6+52
    Q=[];ids=[]
    for i,source in enumerate(S.ids):
        w=S.weights[i];ps=[]
        for A in S.factors:
            y=A[i].ravel();X,z=normalize({int(k):int(y[k]) for k in np.flatnonzero(y)});ps.append(X);w*=z
        Q.append((w,*ps));ids.append(int(source))
    lookup={x:i for i,x in enumerate(ids)};J=[lookup[off+x] for x in [14,16,15,23,0]]
    A=[(Q[j][0],Q[j][3],Q[j][1],Q[j][2]) for j in J];D=try_bridge(A[:2],A[2:4],A[4:],Counter());assert len(D)==4 and tensor(A)==tensor(D)
    E=[r for i,r in enumerate(Q) if i not in J]+[(w,b,c,a) for w,a,b,c in D]
    path=BASE/f'{n-2}x{n}x{n}_m{len(E)}_symbolic_small_Q.txt.gz';write(path,(n-2,n,n),E)
    print(n,len(Q),len(E),path.name,flush=True)
    return dict(n=n,reference=len(Q),bridge=len(E),offset=off,file=path.name)

if __name__=='__main__':
    Z=[run(int(n)) for n in sys.argv[1:]]
    with (BASE/'C-FMM-17-symbolic-small.json').open('x') as out:json.dump(Z,out,indent=2);out.write('\n')
