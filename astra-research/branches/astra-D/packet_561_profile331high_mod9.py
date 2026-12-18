"""Atom 561: two cancelling cubic poles and one simple; complete first carry."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective
from packet_561_profile211_mod27 import tang,codes,rank1
from packet_561_profile221_mod27 import Z0

def main():
    Z,B,h=init();sh=Z.shape
    a,b,c=np.argwhere(Z%3)[0]
    w=int(Z[a,b,c])%3
    F0=list(map(bal,[Z[:,b,c]%3,Z[a,:,c]*w%3,Z[a,b,:]*w%3]))
    H0=mat(tensor(F0).ravel());assert not ((Z-tensor(F0))%3).any()
    L,T=rank1(Z);C=Counter();out=[]
    S={}
    # A rank-one line in the tangent of a rank-one point must share at least two factors.
    for k in range(3):
        for v in projective(sh[k]):
            U=F0.copy();U[k]=bal(v)
            if U[2][np.flatnonzero(U[2])[0]]<0:U[2]=-U[2]
            key=tuple(tuple(r.tolist()) for r in U)
            S.setdefault(key,U)
    for i,U in enumerate(S.values()):
        lay,A=Z0([U])
        E=basis(A)
        assert len(E)==len(lay)
        assert not red(H0,E).any()
        q=coordinates(H0,A)
        d=[np.zeros(len(g),dtype=np.int64) for g in U]
        for (j,k,l),v in zip(lay,bal(q)):d[k][l]=v
        T0=np.zeros_like(Z)
        for j0 in range(3):
            V0=U.copy();V0[j0]=d[j0];T0+=3*tensor(V0)
        assert not (T0%3).any()
        K=Z-T0//3;assert not (K%3).any()
        K=K//3
        E1=[]
        for k,r in enumerate(U):
            for v in np.eye(len(r),dtype=np.int64):
                M=[]
                for l in range(3):
                    if l==k:continue
                    V=U.copy();V[k]=v;V[l]=d[l];M.append(tensor(V))
                E1.append((M[0]+M[1]).ravel())
        E1=basis([*A,*E1])
        idx=[i for i in range(Z.size) if i not in E1]
        M=np.array([red(v,E1)[idx] for v in np.eye(Z.size,dtype=np.int64)],dtype=np.int64)
        y=K.ravel()@M%3
        assert y.any(), (i,'profile330 unexpected')
        D=T@M%3
        a=np.flatnonzero(np.all(D==y,axis=1));b=np.flatnonzero(np.all(D==(-y%3),axis=1))
        C['cases']+=1
        if not len(a) and not len(b):continue
        X=[(L[j],sg) for sg,U0 in [(1,a),(-1,b)] for j in U0]
        out.append(dict(base=[[int(x) for x in v] for v in U],delta=[[int(x) for x in v] for v in d],simple=X,carry=K.tolist(),result_count=len(X)))
        C['cases_pass']+=1;C['simple_options']+=len(X)
        print(i,'candidate simple terms',len(X),'tangent rank',len(E1),flush=True)
    Path('packet_561_profile331high_mod9_result.json').write_text(json.dumps(dict(sha=h,counts=dict(C),survivors=out),indent=2,default=lambda u:int(u))+'\n')
    print(dict(C),flush=True)
if __name__=='__main__':main()
