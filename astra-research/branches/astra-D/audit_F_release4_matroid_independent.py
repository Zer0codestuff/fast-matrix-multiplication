"""Independent 1280-policy certificate using the full annihilator of the pair quotient."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from audit_F_rank15_offblock_independent import F,N,read,bit,linear,basis,red,span

def space(d):
    # Every subspace is the kernel of its unique binary RREF dual.
    S=set()
    for c in range(d+1):
        for P in combinations(range(d),c):
            if not c:S.add(tuple(range(1<<d)));continue
            bits=[(i,j) for i in range(c) for j in range(P[i]+1,d) if j not in P]
            for t in product((0,1),repeat=len(bits)):
                rows=[1<<j for j in P]
                for x,(i,k) in zip(t,bits):rows[i]^=x<<k
                S.add(tuple(x for x in range(1<<d) if all(not bit(x&y) for y in rows)))
    return sorted(S,key=lambda r:(len(r),r))
def pack(V):return sum(int(q)<<i for i,q in enumerate(V))
def pair(a,b):return sum(((a>>i)&1)*b<<(3*i) for i in range(3))
def main():
    H=read('_residual_8cube');I=H['frozen_ids']
    shapes=[16]*3
    Z=np.zeros(shapes,dtype=np.int64)
    for i,j,k in product(range(4),repeat=3):Z[4*i+j,4*j+k,4*k+i]=1
    F0=np.array(H['frozen_tensor_factorization'],dtype=np.int64)%2
    R=(Z-np.einsum('ta,tb,tc->abc',F0[:,0],F0[:,1],F0[:,2],optimize=True))%2
    W0=np.array(H['residual'],dtype=np.int64).reshape(8,8,8)%2
    B=np.array(H['ambient_integer_embeddings'],dtype=np.int64)%2
    assert np.array_equal(R,np.einsum('ai,bj,ck,ijk->abc',*B,W0,optimize=True)%2)
    J=[0,1,20,28]
    V=[F0[I.index(i)] for i in J]
    E=[]
    for k in range(3):
        U=[pack(v) for v in B[k].T];assert len(basis(U))==8
        X=[pack(v[k]) for v in V];A=U.copy()
        for v in X:
            if red(v,basis(A))[0]:A.append(v)
        w=basis(A)
        assert len(w)==(11,11,10)[k]
        C=[red(v,w) for v in X]
        assert all(q==0 for q,t in C)
        E.append([t>>8 for q,t in C])
    E=list(zip(*E));assert all(all(x) for x in E)
    assignment=next(a for a in product(range(3),repeat=4)
       if all(len(basis([e[k] for e,l in zip(E,a) if l==k]))==a.count(k) for k in range(3)))
    S3=space(3);S2=space(2);assert len(S3)==16 and len(S2)==5
    margins=Counter();dist_hist=Counter();border=[];T=0
    for A,B in product(S3,repeat=2):
        a,b=len(A).bit_length()-1,len(B).bit_length()-1
        Y=basis(pair(x,y) for x,y in product(A,B))
        assert len(Y)==a*b
        L=basis(v for v in range(512) if not any(bit(v&y) for y,w in Y.values()))
        Q=[t for t,w in L.values()]
        assert len(Q)==9-a*b
        def pi(x,y,z):
            v=pack([bit(q&pair(x,y)) for q in Q]);d=len(Q)
            return (v if z&1 else 0)|((v if z&2 else 0)<<d)
        dst=0
        for e in E:dst^=pi(*e)
        D={pi(*x) for x in product(range(1,8),range(1,8),range(1,4))}|{0}
        A2={a^b for a,b in combinations(sorted(D),2)}|{0}
        if not dst:d=0
        elif dst in D:d=1
        elif dst in A2:d=2
        elif any(dst^x in A2 for x in D):d=3
        else:
            assert any(dst^x in A2 for x in A2);d=4
        for C in S2:
            c=len(C).bit_length()-1
            old=sum(x not in A or y not in B or z not in C for x,y,z in E)
            margin=a+b+c+old+d-8
            T+=1;margins[margin]+=1;dist_hist[d]+=1
            assert margin>=0
            if margin==0:border.append(dict(A=A,B=B,C=C,dim=[a,b,c],old_outside=old,quotient_rank=d))
    assert T==1280
    out=dict(ambient_residual_embedding_verified=4096,representative=J,outer_coordinates=E,old_terms_independent_assignment=assignment,
             policies=T,margins=dict(margins),rank_distance_histogram=dict(dist_hist),tight=border)
    Path('audit_F_release4_matroid_independent_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':main()
