"""Full, not just triple-projected, carry for surviving two-high packet18 rank-7 cases."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_18_two_high_inside_rank7 import D,P,tangent,mat,subsolve,rank,echelon,projective
from packet_18_inside_unknown_pairspace import kernel
from packet_18_two_high_inside_helper_screen import quick,annihilate,quotient_map,tp,lift,bal
from packet_18_two_high_pairspace_mod9 import smith

def red(v,M):return np.array(P.quotient(v,M),dtype=np.int64)%3
def affine_solutions(A,h):
    J=[]
    for j,u in enumerate(A):
        if rank([*A[J,:],u])>len(J):J.append(j)
    if any(red(h,P.basis(A[J,:]))):return None
    v=np.zeros(len(A),dtype=np.int64)
    v[J]=subsolve(h,A[J,:])
    assert not ((v@A-h)%3).any()
    K=kernel(A.T,len(A))
    print('affine exponent',len(K),flush=True)
    return v,K
def memo_rankones(U,na,nc):
    B=P.basis(U)
    R=np.array([red(v,B) for v in np.eye(na*nc,dtype=np.int64)]).reshape(nc,na,na*nc)
    cands=[]
    for a0 in projective(na):
        a=np.array(a0,dtype=np.int64)
        M=np.einsum('ijk,j->ik',R,a)%3
        if rank(M)==nc:continue
        vs=kernel(M.T,nc)
        for t in projective(len(vs)):
            c=mat(t)@mat(vs)%3
            k=next(j for j,v in enumerate(c) if v)
            c=c*c[k]%3
            assert not red(np.outer(c,a).ravel(),B).any()
            cands.append((a,c))
    return cands
def main():
    sh=P.ZZ.shape;na,nb,nc=sh
    da,db,dc=P.ds
    E=mat(np.eye(na*nc,dtype=np.int64))
    F=P.ZZ.transpose(1,2,0).reshape(nb,-1)
    w,EE,CC=smith(F.T.tolist());EE=np.array(EE,dtype=np.int64)
    assert len(EE)==8
    L=list(D.L0.values());S=mat(D.B)
    G=list(D.GG.items())
    W=json.load(open('packet_18_two_high_inside_rank7_exact_carry_result.json'))['witnesses']
    J0=Counter();out=[];cache={}
    for j,R in enumerate(W):
        ex,m=R['extension'],R['base'];ee,H=G[ex];V=[*L,*H]
        spec=[m,*R['ids']]
        F0=[V[i][0] for i in spec]
        assert rank(F0)==7
        W0=P.basis(F0)
        q=S[0]
        SB=mat([P.quotient(v,W0) for v in S]);assert rank(SB)==1
        g=next(f for f in SB if f.any());p=int(np.flatnonzero(g)[0])
        b0=SB[:,p]*g[p]%3
        _,a0,c0=L[m];a,b,c=[bal(lift(v,d)) for v,d in zip([a0,b0,c0],sh)]
        ca=next(i for i,v in enumerate(c0) if v)
        T0=[*(np.outer(c0,t).ravel() for t in np.eye(da,dtype=np.int64)),
            *(np.outer(t,a0).ravel() for i,t in enumerate(np.eye(dc,dtype=np.int64)) if i!=ca)]
        Q0=mat([P.quotient(t,W0) for t in T0])
        z,K=affine_solutions(Q0,g)
        if ex not in cache:
            _,eA,eC=H[0]
            Q1=np.outer(lift(eC,nc),lift(eA,na)).ravel()
            W1=np.array([*EE,Q1])%3;assert rank(W1)==9
            cache[ex]=memo_rankones(W1,na,nc)
        AC=cache[ex]
        print('case',j,'extension',ex,'AC rank-one pairs',len(AC),flush=True)
        for q in product(range(3),repeat=len(K)):
            dz=(z+(mat(q)@mat(K) if K else 0))%3
            t0=dz@mat(T0)%3
            BA=mat([subsolve(v,F0) for v in (S-b0[:,None]*t0[None,:])%3]).T
            dA=bal(lift(dz[:da],na));dB=bal(lift(BA[0],nb));dC=bal(lift([*dz[da:da+ca],0,*dz[da+ca:]],nc))
            A1=[a+3*dA,b+3*dB,c+3*dC]
            parts=[]
            for l,r in enumerate(spec[1:],1):
                _,a1,c1=V[r]
                parts.append([bal(lift(v,d)) for v,d in zip([a1,BA[l],c1],sh)])
            N=tp(*A1)-tp(a,b,c)
            assert not (N%3).any()
            T=P.ZZ-N//3-sum((tp(*v) for v in parts),np.zeros(sh,dtype=np.int64))
            assert not (T%3).any()
            Y=T//3%3
            # The common first-order high lift r is not fixed. Its contribution
            # is (Dr·Ddelta) of the product with the two varied axes distinct.
            U=[]
            f=[a,b,c];d=[dA,dB,dC]
            for k in range(3):
                for v in np.eye(sh[k],dtype=np.int64):
                    A=[]
                    for h in range(3):
                        if h==k:continue
                        F=f.copy();F[k]=v;F[h]=d[h];A.append(tp(*F))
                    U.append((A[0]+A[1]).ravel())
            static=[v for t in [f,*parts] for v in P.tan(t)]
            E0=P.basis(mat([*U,*static]))
            rhs=red(Y.ravel(),E0)
            J0['affine_classes']+=1
            if not rhs.any():
                J0['zero_clean_pass']+=1
                sol=dict(case=j,extension=ex,base=m,delta=dz.tolist(),clean=None,remaining_envelope_dim=len(E0))
                out.append(sol);print('pass',sol,flush=True)
                continue
            for ac,cc in AC:
                M=[red(tp(ac,v,cc).ravel(),E0) for v in np.eye(nb,dtype=np.int64)]
                if any(red(rhs,P.basis(mat(M)))):continue
                ii=[]
                for l,f0 in enumerate(M):
                    if rank([*[M[h] for h in ii],f0])>len(ii):ii.append(l)
                z0=np.zeros(nb,dtype=np.int64)
                z0[ii]=subsolve(rhs,[M[h] for h in ii])
                assert not red((Y-tp(ac,z0,cc)).ravel(),E0).any()
                J0['rank_one_pass']+=1
                sol=dict(case=j,extension=ex,base=m,delta=dz.tolist(),clean=[ac.tolist(),z0.tolist(),cc.tolist()],remaining_envelope_dim=len(E0))
                out.append(sol);print('pass',sol,flush=True)
        if j%5==0:print(j,dict(J0),flush=True)
    D0=dict(scope='two equal quadratic poles, six simple, one clean; p in S, rank7 compact residue chart; finite full carry mod27',scans=dict(J0),solutions=out,extensions={ex:len(G0) for ex,G0 in cache.items()})
    Path('packet_18_two_high_inside_mod27_result.json').write_text(json.dumps(D0,indent=2,default=lambda u:int(u))+'\n')
    print(dict(J0),flush=True)
if __name__=='__main__':main()
