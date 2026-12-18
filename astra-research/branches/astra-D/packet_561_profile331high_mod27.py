"""Full carry of two cancelling cubic poles, a simple pole, and two integral products."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective,kernel
from packet_561_profile211_mod27 import tang,codes,rank1
from packet_561_profile221_mod27 import Z0

def main():
    Z,B,h=init();F=json.load(open('packet_561_profile331high_mod9_result.json'))['survivors']
    L,T=rank1(Z);stats=Counter();out=[]
    for a,F0 in enumerate(F):
        U=[np.array(y,dtype=np.int64) for y in F0['base']]
        D=[np.array(y,dtype=np.int64) for y in F0['delta']]
        K=np.array(F0['carry'],dtype=np.int64)
        lay,A=Z0([U]);d0=len(lay)
        G=[]
        for j,k,i in lay:
            v=np.eye(len(U[k]),dtype=np.int64)[i]
            M=[]
            for l in range(3):
                if l==k:continue
                V=U.copy();V[k]=v;V[l]=D[l];M.append(tensor(V))
            G.append((M[0]+M[1]).ravel())
        A=mat([*G,*A]);ii=[]
        for i,v in enumerate(A):
            if rank([*A[ii,:],v])>len(ii):ii.append(i)
        N=kernel(A.T,len(A))
        for b,(S,sg) in enumerate(F0['simple']):
            S=[bal(y) for y in S];S[2]*=sg
            Y=(K-tensor(S))%3
            q=np.zeros(len(A),dtype=np.int64);q[ii]=coordinates(Y.ravel(),A[ii,:])
            E1=basis([*A,*tang(S)])
            keep=[k for k in range(Z.size) if k not in E1]
            M=np.array([red(v,E1)[keep] for v in np.eye(Z.size,dtype=np.int64)])
            Q=T@M%3
            U0=codes(Q);U1=codes(-Q%3)
            keys=np.unique(np.r_[U0,U1,0])
            count=0;cases=0
            for uu in product(range(3),repeat=len(N)):
                z=(q+(mat(uu)@mat(N) if N else 0))%3
                r=[v.copy() for v in U]
                for (j,k,i),v in zip(lay,bal(z[:d0])):r[k][i]+=3*v
                D1=[d0.copy() for d0 in D]
                for (j,k,i),v in zip(lay,bal(z[d0:])):D1[k][i]+=3*v
                T1=np.zeros_like(Z)
                for k in range(3):
                    V0=r.copy();V0[k]=D1[k];T1+=tensor(V0)
                # For pole order 4 the extra 9*quadratic term in a one-axis
                # tangent lies in the same tangent chart and drops in quotient.
                C=Z-T1-3*tensor(S)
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
    Path('packet_561_profile331high_mod27_result.json').write_text(json.dumps(dict(sha=h,stats=dict(stats),surviving=out),indent=2,default=lambda u:int(u))+'\n')
    print(dict(stats),flush=True)
if __name__=='__main__':main()
