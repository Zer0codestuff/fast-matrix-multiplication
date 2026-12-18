"""Recompute all four-release branch counts and verify raw ambient mode transports."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
import json
import numpy as np
from audit_F_rank15_offblock_independent import F,N,read,bit,linear,basis,red,span,trans,prod,inv,pack

def main():
    H=read('_residual_8cube')
    R=np.array(H['residual'],dtype=np.int64).reshape(8,8,8)%2
    Z=np.array(H['frozen_tensor_factorization'],dtype=np.int64)%2
    I=H['frozen_ids'];f=dict(zip(I,Z))
    B=np.array(H['ambient_integer_embeddings'],dtype=np.int64)%2
    L=np.array(H['ambient_integer_retractions'],dtype=np.int64)%2
    assert np.array_equal(B.shape,(3,16,8)) and np.array_equal(L.shape,(3,8,16))
    assert all(np.array_equal(L[k]@B[k]%2,np.eye(8,dtype=np.int64)) for k in range(3))
    def code(v):return sum(int(q)<<i for i,q in enumerate(v))
    Q=[[code((t[k]+B[k]@(L[k]@t[k]))%2) for k in range(3)] for t in Z]
    E=[sorted({q[k] for q in Q}) for k in range(3)]
    assert all(len(e)==len(basis(e))==8 for e in E)
    A={i:tuple(E[k].index(v) for k,v in enumerate(q)) for i,q in zip(I,Q)}
    assert len(set(A.values()))==32
    assert all(len({(q[j],q[k]) for q in A.values()})==32 for j,k in combinations(range(3),2))
    def peel(U):
        V=set(U)
        while V:
            C=[Counter(A[j][k] for j in V) for k in range(3)]
            remove=[j for j in V if sum(C[k][A[j][k]]==1 for k in range(3))>=2]
            if not remove:break
            V-=set(remove)
        return tuple(sorted(V))
    cnt={};bad={};allbad=[]
    for n in range(1,5):
        S=[U for U in combinations(I,n) if peel(U)]
        cnt[n]=dict(all=math_comb(len(I),n),peeled=math_comb(len(I),n)-len(S))
        assert not S or n==4
        if n==4:
            for U in S:
                P=[len({A[j][k] for j in U}) for k in range(3)]
                t=tuple(sorted(P));assert t in ((2,2,4),(2,3,3))
                bad.setdefault(t,[]).append(U)
                if t==(2,2,4):
                    k=P.index(4)
                    x,y=sorted([m for m in range(3) if m!=k])
                    G={i:(A[i][x],A[i][y]) for i in U}
                    assert len(set(G.values()))==4
                    found=False
                    for a in product((x,y),repeat=4):
                        S0=[(m,A[i][m]) for i,m in zip(U,a)]
                        if len(set(S0))==4:found=True;break
                    assert found
                else:allbad.append(U)
    assert len(bad[2,2,4])==72 and len(allbad)==288
    T=read('_ambient_mode_permutation_transports')['mode_transports']
    orbit=set();rep=(0,1,20,28);seen_modes=set()
    def mc(G,n):return np.array([[(v>>i)&1 for v in G] for i in range(n)],dtype=np.int64)
    def mx(G):return np.transpose(G)
    for G in T:
        p=G['mode_permutation'];seen_modes.add(tuple(p))
        odd=bool(sum(p[i]>p[j] for i,j in combinations(range(3),2))%2)
        assert G['transpose_all_modes']==odd
        T0=np.transpose(R,p);S0=G['preserve_frozen_transports']
        f0=Z[:,p,:].reshape(32,3,4,4)
        if odd:f0=f0.transpose(0,1,3,2)
        assert len(S0)==192
        for pi in S0:
            la=pi['ambient'];AA=[mc(u,4) for u in la];AI=[np.array(inv(trans(u,4)),dtype=np.int64) for u in []]
            AI=[np.array([[(v>>i)&1 for i in range(4)] for v in inv(trans(u,4))],dtype=np.int64) for u in la]
            assert all(np.array_equal(a@b%2,np.eye(4,dtype=np.int64)) for a,b in zip(AA,AI))
            coeff=[]
            for k,ρ in enumerate(pi['induced']):
                S=mc(ρ,8)
                assert len(basis(ρ))==8
                coeff.append(S)
                E0=B[p[k]].T.reshape(8,4,4)
                if odd:E0=E0.transpose(0,2,1)
                img=(AA[k]@E0@AI[(k+1)%3]%2).reshape(8,16).T
                assert np.array_equal(img,B[k]@S%2)
                imgA=(AA[k]@f0[:,k]@AI[(k+1)%3]%2).reshape(32,16)
                assert all(np.array_equal(imgA[j],f[pi['anchor_permutation'][str(i)]][k]) for j,i in enumerate(I))
            assert np.array_equal(np.einsum('ai,bj,ck,ijk->abc',*coeff,T0,optimize=True)%2,R)
            u=tuple(sorted(pi['anchor_permutation'][str(i)] for i in rep))
            assert u in allbad
            orbit.add(u)
    assert len(seen_modes)==6 and orbit==set(allbad)
    result=dict(counts=cnt,unpeeled_shape_histogram={str(t):len(v) for t,v in bad.items()},
                rectangle_matching_checked=len(bad[2,2,4]),total_raw_transports=sum(len(t['preserve_frozen_transports']) for t in T),
                one_hard_orbit=len(orbit),representative=rep)
    Path('audit_F_release4_coverage_independent_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)
def math_comb(n,r):
    a=1
    for i in range(r):a=a*(n-i)//(i+1)
    return a
if __name__=='__main__':main()
