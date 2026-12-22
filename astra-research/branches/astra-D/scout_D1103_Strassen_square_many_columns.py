#!/usr/bin/env python3
"""Scan genuinely new component dimensions on two-row many-column charts."""
import numpy as np
from itertools import product, permutations, combinations
import json
from pathlib import Path
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
X,_=standard();X=X.reshape(7,3,2,2)
R=np.stack([X[:,a]@X[:,(a+1)%3]@X[:,(a+2)%3]for a in range(3)],axis=1)
from verify_D1094_Strassen_square_checkerboard_components import stab
from scout_D1097_Strassen_square_larger_checkerboard import stab2,tangent,pair_proj
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P
from scout_D1079_Strassen_squared_one_sided_component import make

def sample(C0,C1):
    for k in range(7):
        if k not in (C0,C1): yield k

def gen(r,c,seed):
    rng=np.random.default_rng(seed)
    U=np.repeat(X[None],7,axis=0)%P;V=U.copy();G=[]
    for i,t in sorted(r.items()):
        V[i],H=stab(X,R,t[0],rng);G.append(('inner',i,t,H))
    for j,t in sorted(c.items()):
        U[j],H=(stab(X,R,t[0],rng)if len(t)==1 else stab2(X,R,t,rng));G.append(('outer',j,t,H))
    Y=np.array([[q(np.kron(U[j,i,a],V[i,j,a]))for a in range(3)]for i,j in product(range(7),repeat=2)])
    return Y,U,V,G

def main():
    import sys
    P0=tuple(map(int,sys.argv[1:]))
    start=P0[0] if P0 else 0
    F=Path(f'scout-D1103-Strassen-square-many-columns-{start}.json')
    D=[]
    E=np.zeros((16,16,16),np.int64)
    for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
    for ds in [((0,1),(1,3)),((0,2),(1,3)),((1,2),(1,3)),((1,3),(1,3)),((0,1),(2,5))][start:]:
        C0,C1=ds[0];A0,A1=ds[1]
        r={A0:(C1,),A1:(C0,)}
        for ns in [5,4,3,2,1]:
            reached=False
            for extra in combinations(sample(C0,C1),ns):
                c={C0:(A0,),C1:(A1,)}|{j:(A0,A1)for j in extra}
                assert all(i in c[j] or j in r[i]for i,j in product(r,c))
                for repeat in range(2):
                    seed=110300+7*sum(extra)+31*C0+37*C1+53*A0+67*A1+repeat
                    Y,U,V,G=gen(r,c,seed)
                    assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Y.reshape(49,3,16).transpose(1,0,2))))
                    J=make(Y);L=tangent(X,R,Y,U,V,r,c)
                    a,b=gm(L),gm(J)
                    K=Y.reshape(7,7,3,16)
                    row=[[gm(K[i,:,h])for h in range(3)]for i in range(7)]
                    col=[[gm(K[:,i,h])for h in range(3)]for i in range(7)]
                    v=dict(r=r,c=c,seed=seed,conditional_gauges=G,parameter_rank=a,Brent_rank=b,rows=row,cols=col)
                    D.append(v);F.write_text(json.dumps(D,separators=(',',':'))+'\n')
                    print(ds,extra,a,2352-b,('MATCH' if a+b==2352 else ''),flush=True)
                    if a+b==2352:
                        reached=True
                        break
                if reached:break
            if ns<=3 and not reached:break
if __name__=='__main__': main()
