"""Atom561: exact first-order census for three quadratic poles."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective
from packet_561_profile211_mod27 import tang

def pack(v):
    u=f=0
    for i,x in enumerate(v):
        if x==1:u|=1<<i
        elif x==2:f|=1<<i
    return u,f
def add(X,Y,mask):
    a,b=X;c,d=Y;A=mask^(a|b);C=mask^(c|d)
    return (a&C)|(A&c)|(b&d),(b&C)|(A&d)|(a&c)
def neg(X):return X[::-1]
def main():
    Z,B,h=init();sh=Z.shape
    a,b,c=np.argwhere(Z%3)[0];w=int(Z[a,b,c])%3
    F0=list(map(bal,[Z[:,b,c]%3,Z[a,:,c]*w%3,Z[a,b,:]*w%3]))
    H0=(Z-tensor(F0))//3%3
    assert not ((Z-tensor(F0))%3).any()
    E0=basis(tang(F0))
    stats=Counter();seen=set();po=[]
    def cases(U,origin):
        key=tuple(sorted(pack(tensor(t).ravel()%3) for t in U))
        if key in seen:return
        seen.add(key)
        T=Z-sum(tensor(t) for t in U)
        assert not (T%3).any()
        q=T//3%3
        E=basis([v for t in U for v in tang(t)])
        stats[origin+'_cases']+=1
        if red(q.ravel(),E).any():return
        stats[origin+'_passes']+=1
        R=dict(origin=origin,residues=[[[int(a) for a in v] for v in f] for f in U],first_carry=(T//3).tolist())
        po.append(R)
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        m=(1<<(sh[q]*sh[p]))-1
        V=[];D={}
        for A,B in product(projective(sh[q]),projective(sh[p])):
            a,b=bal(A),bal(B)
            for s in (-1,1):
                o=(a,s*b);M=np.outer(*o).ravel()%3
                r=pack(M);D[r]=len(V);V.append((r,o,M))
        z0=pack(np.outer(F0[q],F0[p]).ravel()%3)
        f=next(int(i) for i in np.flatnonzero(F0[k]))
        I=np.eye(sh[k],dtype=np.int64)
        P=I[[i for i in range(sh[k]) if i!=f],:]
        P[:,f]=-F0[k][[i for i in range(sh[k]) if i!=f]]*F0[k][f]
        A=P@np.moveaxis(H0,[k,q,p],[0,1,2]).reshape(sh[k],-1)%3
        R=[pack(v) for v in A if v.any()]
        for i,(r,U,M0) in enumerate(V):
            t=add(z0,neg(r),m)
            for j in range(i,len(V)):
                v,W,M1=V[j]
                q0=D.get(add(t,neg(v),m),-1)
                if q0<j:continue
                u,X,M2=V[q0];stats[f'common_{k}_all']+=1
                S={ (0,0) }
                for p0 in (r,v,u):S={a for z in S for a in (z,add(z,p0,m),add(z,neg(p0),m))}
                if any(z not in S for z in R):continue
                UU=[]
                for A0,B0 in (U,W,X):
                    s=[None]*3;s[k]=F0[k];s[q]=A0;s[p]=B0;UU.append(s)
                cases(UU,f'common_{k}')
        print(k,dict(stats),flush=True)
    for a0,b0,c0 in product(*(list(projective(k)) for k in sh)):
        W=list(map(bal,(a0,b0,c0)))
        N=W.copy();N[-1]=-N[-1]
        cases([F0,W,N],'cancel')
    print(dict(stats),'passes',len(po),flush=True)
    Path('packet_561_profile222_mod9_result.json').write_text(json.dumps(dict(sha=h,stats=dict(stats),surviving=po),indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
