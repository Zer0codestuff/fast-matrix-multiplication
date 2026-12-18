"""Verify the explicit skew null vectors and full rank on a repaired minor."""
from lita_multi_cut import P,OLD,square,pivots,ref,select
from construct import basis
import numpy as np
from itertools import combinations
import json,sys,math

def edge_ids(d):
    off=16*math.comb(d+1,3)
    out={}
    for i,j in combinations(range(d),2):
        for u,v in ((i,j),(j,i)):
            out[u,v]=off
            off+=6 if (u,v)==(0,1) else 12
    return out
def defect(n,k):
    src=square(ref,n);d=n//2;R=list(range(2,2+k))
    U,V=basis(d);ids=edge_ids(d)
    R0=R[:-1]
    result=[]
    for o in (0,1):
        a,b=((0,False),(2,True))[o];F0=src.factors[a]
        if b:
            Fy=F0.transpose(0,2,1)[:,R,:]
        else:
            Fy=F0[:,[d+r for r in R],:]
        Fy=Fy.reshape(src.rank,k*n); B=Fy%65521
        J=[j for r in R for j in pivots(n,r)[o]]
        elig,c,basis0=select(B,J)
        assert len(J)==k*n
        assert k*n-len(c)==k*(k-1)//2
        dims=0; verify=[]
        fix=[(r,0) for r in R0]+list(combinations(R0,2))
        fixes=[ids[i,j]+(2 if o==0 else 0) for i,j in fix]
        for r,j in combinations(R,2):
            X=np.zeros((n,n),dtype=np.int64)
            if o==0:
                for i,h,v in ((r,j,1),(j,r,-1)):
                    X[i,h]=X[i,d+h]=v;X[d+i,h]=X[d+i,d+h]=-v
                Y=V.T@X@U
                assert not np.delete(Y,[d+r for r in R],axis=0).any()
            else:
                for i,h,v in ((r,j,1),(j,r,-1)):
                    X[h,i]=X[h,d+i]=v;X[d+h,i]=X[d+h,d+i]=-v
                Y=V.T@X@U
                assert not np.delete(Y,R,axis=1).any()
            y=Y.reshape(n*n)
            assert not (F0[J].reshape(len(J),n*n)@y).any()
            verify.append((F0[fixes].reshape(len(fixes),n*n)@y).tolist())
            dims+=1
        # The explicit forms on the pairs are sufficient after restriction.
        C=[*elig,*fixes]; q0,c,b0=select(B,C)
        assert len(q0)==k*n and all(x in q0 for x in fixes)
        result.append(dict(side=o,ranks=[len(elig),len(q0)],skew_vectors=dims,canonical_fix_ids=fixes,canonical_pairing=verify))
    return dict(n=n,k=k,res=result)
if __name__=='__main__':
    data=[defect(n,k) for n,k in [(10,2),(12,3),(16,4),(20,5),(22,6)]]
    print([(a['n'],a['k'],[v['ranks'] for v in a['res']]) for a in data])
    if len(sys.argv)>1:
        with (P/sys.argv[1]).open('x') as out:json.dump(data,out,indent=2);out.write('\n')
