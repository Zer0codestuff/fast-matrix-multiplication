"""Full mod27 carry for two quadratic poles plus one simple, all 36 leading families."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective,kernel
from packet_561_profile211_mod27 import tang,codes,rank1

def Z0(U):
    lay=[];D=[]
    for j,S in enumerate(U):
        for k,r in enumerate(S):
            skip=-1 if k==2 else int(np.flatnonzero(r)[0])
            for i in range(len(r)):
                if i==skip:continue
                V=S.copy();V[k]=np.eye(len(r),dtype=np.int64)[i]
                D.append(tensor(V).ravel())
                lay.append((j,k,i))
    return lay,mat(D)
def main():
    Z,B,h=init();F=json.load(open('packet_561_profile221_mod9_result.json'))['survivors']
    L,T=rank1(Z);stats=Counter();out=[]
    for a,F0 in enumerate(F):
        U=[[np.array(y,dtype=np.int64) for y in F0[t]] for t in ('first','second')]
        K=np.array(F0['carry'],dtype=np.int64)
        lay,A=Z0(U)
        E=basis(A);ii=[]
        for i,v in enumerate(A):
            if rank([*A[ii,:],v])>len(ii):ii.append(i)
        N=kernel(A.T,len(A))
        for b,(S,sg) in enumerate(F0['simple']):
            assert S is not None
            S=[bal(y) for y in S];S[2]*=sg
            Y=(K-tensor(S))%3
            q=np.zeros(len(A),dtype=np.int64);q[ii]=coordinates(Y.ravel(),A[ii,:])
            E1=basis([*A,*tang(S)])
            keep=[k for k in range(Z.size) if k not in E1]
            M=np.array([red(v,E1)[keep] for v in np.eye(Z.size,dtype=np.int64)])
            Q=T@M%3
            U0=codes(Q);U1=codes(-Q%3)
            keys=np.unique(np.r_[U0,U1,0])
            count=0;bad=0;cases=0
            for uu in product(range(3),repeat=len(N)):
                z=(q+(mat(uu)@mat(N) if N else 0))%3
                W=[[v.copy() for v in f] for f in U]
                for (j,k,i),v in zip(lay,bal(z)):W[j][k][i]+=3*v
                C=Z-sum(tensor(t) for t in W)-3*tensor(S)
                assert not (C%9).any()
                y=C.ravel()//9%3@M%3
                stats['checked']+=1;cases+=1
                got=[]
                kt=int(codes(y.reshape(1,-1))[0])
                if np.any(keys==kt):got.append((0,None))
                for sg in (-1,1):
                    C0=codes((y-sg*Q)%3)
                    jj=np.minimum(np.searchsorted(keys,C0),len(keys)-1)
                    hits=np.flatnonzero(keys[jj]==C0)
                    if len(hits):
                        got.append((sg,[(int(k),int(C0[k])) for k in hits]))
                if got:
                    stats['pass']+=1;count+=1
                    out.append(dict(first_case=a,simple_case=b,first_order_delta=list(map(int,z)),clean_count=sum(len(k) if k is not None else 1 for _,k in got),quotient_dim=len(keep),scaled_carry=(C//9).tolist()))
            print(a,b,'kernel dim',len(N),'enumerated',cases,'passed',count,flush=True)
    Path('packet_561_profile221_mod27_result.json').write_text(json.dumps(dict(sha=h,stats=dict(stats),surviving=out),indent=2,default=lambda u:int(u))+'\n')
    print(dict(stats),flush=True)
if __name__=='__main__':main()
