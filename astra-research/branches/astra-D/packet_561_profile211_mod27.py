"""Full mod27 lift for all 36 first layers of the 561 profile (2,1,1,+2 integral)."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective,kernel

def tang(V):
    O=[]
    for k,r in enumerate(V):
        for a in np.eye(len(r),dtype=np.int64):
            S=V.copy();S[k]=a;O.append(tensor(S).ravel())
    return O
def rank1(Z):
    sh=Z.shape
    L=list(product(*(tuple(projective(k)) for k in sh)))
    T=np.array([tensor([np.array(f,dtype=np.int64) for f in t]).ravel() for t in L],dtype=np.int64)%3
    return L,T
def codes(T):
    if not T.shape[1]:return np.zeros(T.shape[0],dtype=np.int64)
    assert T.shape[1]<40
    return T@np.array([3**i for i in range(T.shape[1])],dtype=np.int64)
def main():
    Z,B,h=init();sh=Z.shape
    F0=json.load(open('packet_561_profile211_result.json'))
    L,T=rank1(Z)
    stats=Counter();out=[]
    for i,W in enumerate(F0['cases']):
        H0=[np.asarray(z,dtype=np.int64) for z in W['high_factorization']]
        H=[mat(t) for t in H0]
        K=np.asarray(W['target_remainder'],dtype=np.int64)
        for j,S in enumerate(W['simple_residues']):
            X=[[np.array(r,dtype=np.int64) for r in t] for t in S]
            Y=K-sum(tensor(t) for t in X)
            assert not (Y%3).any()
            Y=Y//3%3
            E=basis([*tang(list(H)),*[q for t in X for q in tang(t)]])
            keep=[k for k in range(Z.size) if k not in E]
            M=np.array([red(v,E)[keep] for v in np.eye(Z.size,dtype=np.int64)])
            Q=T@M%3;y=Y.ravel()@M%3
            U=codes(Q);V=codes(-Q%3)
            D={0:[(-1,0)]}
            for k,(a,b) in enumerate(zip(U,V)):
                D.setdefault(int(a),[]).append((k,1))
                D.setdefault(int(b),[]).append((k,2))
            r0=int(codes(y.reshape(1,-1))[0]);s0=D.get(r0,[])
            good=list(((-1,0),b) for b in s0)
            for sg in (-1,1):
                U1=codes((y-sg*Q)%3);s=(1 if sg>0 else 2)
                for k,v in enumerate(U1):
                    for f in D.get(int(v),[]):
                        if f[0]<k and f[0]!=-1:continue
                        good.append(((k,s),f))
            print(i,j,'quotient dim',len(keep),'two integral clean possibilities',len(good),flush=True)
            stats[len(good)]+=1
            if good:
                out.append(dict(first_case=i,second_case=j,carry=Y.tolist(),tangent_rank=len(E),clean_pairs=[[((L[k] if k>=0 else []),s) for k,s in u] for u in good]))
    D0=dict(sha=h,profiles='2,1,1+2 integral',total=sum(stats.values()),histogram=dict(stats),surviving=out)
    Path('packet_561_profile211_mod27_result.json').write_text(json.dumps(D0,indent=2,default=lambda u:int(u))+'\n')
    print(dict(stats),flush=True)
if __name__=='__main__':main()
