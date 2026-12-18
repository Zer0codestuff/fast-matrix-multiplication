"""Find oblique deletion rays from repeated rank-one coefficient factors."""
from collections import defaultdict, Counter
from math import gcd
import json,sys
from pathlib import Path
import numpy as np
from five_cut_transport import get_seed,cut_recipe,construct_prefix,labels,symbolic
HERE=Path(__file__).resolve().parent


def run(d):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C)
    L=labels(d);T=[symbolic(L[i],d) for i in map(int,w.ids)];R=[list(range(2*d)) for _ in range(3)]
    for i in C:R[i['cut'][0]].pop(i['cut'][1])
    ans=[]
    for j in range(3):
        for f in ('row','col'):
            x=(j-1)%3 if f=='row' else j;X=w.factors[x];X=X if f=='row' else X.transpose(0,2,1)
            ords=[[i for i,k in enumerate(R[j]) if k//d==c and 5<=k%d<d-1] for c in range(2)]
            fi=[(i,k) for i,k in enumerate(R[j]) if k%d<5 or k%d==d-1];res=defaultdict(Counter)
            for i,A in enumerate(X):
                k,l=divmod(int(np.flatnonzero(A)[0]),A.shape[1]);r=A[k];g=int(np.gcd.reduce(r));r=r//(g if A[k,l]>0 else -g)
                if any(np.count_nonzero(r[h]!=r[h[0]]) for h in ords):continue
                if not any(r[k] for k,_ in fi):continue
                if not np.array_equal(A*int(r[l]),np.outer(A[:,l],r)):continue
                vec=tuple(map(int,r));res[vec][T[i]]+=1
            for a,q in sorted(res.items(),key=lambda z:sum(z[1].values()),reverse=True)[:12]:
                dct={'axis':j,'mode':f,'count':sum(q.values()),'coord_support':[(R[j][l],c) for l,c in enumerate(a) if c],
                     'tags':[[k,t] for k,t in sorted(q.items())]}
                ans.append(dct);print('ray',j,f,dct['count'],dct['coord_support'],flush=True)
    (HERE/f'direction-scout-d{d}.json').write_text(json.dumps(dict(d=d,base=w.rank,results=ans),indent=2))

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 9)
