"""Look for new DPS201 ambient rational curves with both input legs linear."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat
from reconstruct_DPS48_full_tangent import get_data
from scout_DPS48_four_and_five_params import target
import json,time,sys
def run(p):
    H=json.loads(Path('DPS48-FULL-TANGENT-201-EXACT-QUOTIENT.json').read_bytes());K=[]
    A,D=get_data('201');A=np.asarray(A,dtype=np.int64)%p
    for X in H['vectors']:
        U=np.zeros(2304,dtype=np.int64)
        for i,v in X:U[i]=int(v)%p
        K.append(U.reshape(3,48,16))
    K=np.asarray(K,dtype=np.int64);E=np.eye(10,dtype=np.int64).tolist()
    L=json.loads(Path('DPS48-FULL-TANGENT-201-SPARSE-SCOUT.json').read_bytes())['top']
    X=[list(map(int,q['coords']))for q in L]
    X=[*X,*E]
    W=[];tm=time.monotonic()
    def rank(U,V,Y):
        R=(np.einsum('ri,rj->ijr',U,V,dtype=np.int64,optimize=True).reshape(256,48)%p).tolist()
        return nmod_mat([a+b for a,b in zip(R,Y,strict=True)],p).rank()
    def choose(S,a,h):
        V=S[a].copy()
        if h==-2:
            for i,R in enumerate(A[a]):
                j=next(j for j,x in enumerate(R)if x);V[i]=(V[i]-int(V[i,j])*pow(int(R[j]),-1,p)*R)%p
        if h>=0:
            for i,R in enumerate(A[a]):
                if R[h]:V[i]=(V[i]-int(V[i,h])*pow(int(R[h]),-1,p)*R)%p
        return V
    for n,u in enumerate(X):
        S=np.einsum('i,irjk->rjk',np.asarray(u,dtype=np.int64),K,dtype=np.int64,optimize=True)%p
        Z=[]
        for a,b in combinations(range(3),2):
            c=3-a-b;Y=target(a,b,c);G=[]
            q=[choose(S,a,i)for i in range(-2,16)]
            r=[choose(S,b,i)for i in range(-2,16)]
            for i,j in product(range(len(q)),range(len(r))):
                U,V=q[i],r[j]
                if not np.any(U)or not np.any(V):continue
                k=rank((A[a]+U)%p,(A[b]+V)%p,Y)
                if k!=48:continue
                J=[rank((A[a]+z*U)%p,(A[b]+z*V)%p,Y)for z in (2,-1,3)]
                if max(J)>48:continue
                G.append([i-2,j-2])
            Z.append(dict(hold_linear=(a,b),successful_gauges=G))
        item=dict(ray=n,tangent=u,history=Z);W.append(item)
        print(n,u,[(e['hold_linear'],e['successful_gauges'][:8])for e in Z],time.monotonic()-tm,flush=True)
        Path(f'DPS48-DOUBLE-LINEAR-PAIR-p{p}.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 65521)
