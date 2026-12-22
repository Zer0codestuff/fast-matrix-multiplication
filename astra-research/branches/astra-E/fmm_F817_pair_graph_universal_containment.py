#!/usr/bin/env python3
"""Check coordinate-free constraint containment for the fixed 13 dyads."""
from fmm_F816_masked5_first_order_pair_graph_scout import *

def test(p,lo,hi):
    tape=[[mod(f,p)for f in t] for t in X13]
    Q,G,W,info=basis_old(tape,p,32)
    k=len(G);N=(hi-lo+1)*k
    rij=[(i,r)for i in range(k)for r in range(lo,hi+1)]
    E={}
    for h,(i,r) in enumerate(rij):
        B=tape[i][1]
        for (c,e),v in B.items():
            cq=2*(c//10-1)+(c%10-1)
            for j,g in enumerate(G):
                for (u,n),w in g.items():
                    if u!=i or n+e+r>-1:continue
                    F=E.setdefault(n+e+r,np.zeros((4,k,N),dtype=np.int64))
                    F[cq,j,h]+=v*w
    E={u:v%p for u,v in E.items()}
    J=E[-1];W1=(np.array([W.T@e for e in J])%p)
    cols=[m[:,j,:].reshape(-1) for e,m in sorted(E.items())if e<-1 for j in range(k)]
    cols.extend(W1[:,j,:].reshape(-1)for j in range(W.shape[1]))
    Tar=J.transpose(1,0,2).reshape(k,-1).T
    A=np.array(cols,dtype=np.int64).T
    z=lsys(A,Tar,p)
    print(p,lo,hi,A.shape,rank(A,p),rank(np.column_stack([A,Tar]),p),'universal?',z is not None,flush=True)
    if z is None:
        for j in range(k):
            print(j,lsys(A,Tar[:,j:j+1],p)is not None)
    if z is not None:
        C=z[0];print([[(i,int(v))for i,v in enumerate(C[:,j])if v]for j in range(C.shape[1])])
if __name__=='__main__':
    for p in (101,103):
        for lo,hi in ((-1,1),(-2,1),(-3,4)):
            test(p,lo,hi)
