"""Atom 561 leading carry for two quadratic poles plus one simple."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective
from packet_561_profile211_mod27 import tang,codes,rank1

def main():
    Z,B,h=init();sh=Z.shape
    a,b,c=np.argwhere(Z%3)[0]
    w=int(Z[a,b,c])%3
    R0=list(map(bal,[Z[:,b,c]%3,Z[a,:,c]*w%3,Z[a,b,:]*w%3]))
    assert not ((Z-tensor(R0))%3).any()
    L,T=rank1(Z);C=Counter();out=[]
    S={}
    for k in range(3):
        q0=R0[k]
        for x0 in product(range(3),repeat=sh[k]):
            x=bal(x0);y=bal(q0-x)
            if not x.any() or not y.any():continue
            u0=R0.copy();u1=R0.copy();u0[k]=x;u1[k]=y
            P=tuple(sorted((tuple(tensor(t).ravel()%3) for t in (u0,u1))))
            S.setdefault(P,(u0,u1))
    # Any nontrivial two-term sum to a rank-one tensor has the same two
    # directions in both terms; the proportional case is included above.
    for i,(U,V) in enumerate(S.values()):
        K=Z-tensor(U)-tensor(V)
        assert not (K%3).any()
        K=K//3
        E=basis([*tang(U),*tang(V)])
        idx=[i for i in range(Z.size) if i not in E]
        M=np.array([red(v,E)[idx] for v in np.eye(Z.size,dtype=np.int64)],dtype=np.int64)
        y=K.ravel()@M%3
        # First reject by cheap two-axis projection rank necessary for remaining term.
        Q=T@M%3
        x1=np.flatnonzero(np.all(Q==y,axis=1));x2=np.flatnonzero(np.all(Q==(-y%3),axis=1))
        C['cases']+=1
        if not len(x1) and not len(x2) and y.any():continue
        X=[(L[j],sg) for sg,U0 in [(1,x1),(-1,x2)] for j in U0]
        if not y.any():X.append((None,0))
        out.append(dict(first=[[int(t) for t in z] for z in U],second=[[int(t) for t in z] for z in V],simple=X,carry=K.tolist(),result_count=len(X)))
        C['cases_pass']+=1;C['simple_options']+=len(X)
        print(i,'candidate simple terms',len(X),'tangent rank',len(E),flush=True)
    Path('packet_561_profile221_mod9_result.json').write_text(json.dumps(dict(sha=h,counts=dict(C),survivors=out),indent=2,default=lambda u:int(u))+'\n')
    print(dict(C),flush=True)
if __name__=='__main__':main()
