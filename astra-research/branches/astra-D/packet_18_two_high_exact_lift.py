"""Exact balanced lifts of the constructive (2,2,1,1,1,1,1,1) residual profile."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from sympy import Matrix
from packet_18_two_high_scout import D,P,tangent,mat,subsolve
from packet_18_fixedspan_pair_moves import B,AC,W,score
from packet_18_new_pairspan_secant import echelon,reduced,mod

def zeros_affine(M,y):
    ch=[np.zeros(len(M),dtype=np.int64) for _ in range(len(M))]
    R={};K=[]
    for i,r in enumerate(M):
        x=mat(r);u=ch[i].copy();u[i]=1
        for j,(z,t) in R.items():
            a=x[j];x=(x-a*z)%3;u=(u-a*t)%3
        k=np.flatnonzero(x)
        if not len(k):K.append(u);continue
        j=int(k[0]);a=x[j];R[j]=(a*x%3,a*u%3)
    v=mat(y);w=np.zeros(len(M),dtype=np.int64)
    for j,(z,t) in R.items():
        a=v[j];v=(v-a*z)%3;w=(w+a*t)%3
    assert not v.any()
    assert len(K)<7
    for s in product(range(3),repeat=len(K)):
        yield (w+(mat(s)@mat(K) if K else 0))%3

def bal(t,n):
    t=np.asarray(t,dtype=np.int64)%3
    a=np.where(t==2,-1,t)
    return np.concatenate([a,np.zeros(n-len(a),dtype=np.int64)])

def term(a,b,c):return np.einsum('i,j,k->ijk',a,b,c)

def rankp(A):
    B=np.copy(A)%mod
    k=0
    for i in range(B.shape[1]):
        j=np.flatnonzero(B[k:,i]);p=mod
        if not len(j):continue
        j0=k+int(j[0]);B[[k,j0]]=B[[j0,k]];a=pow(int(B[k,i]),-1,p)
        B[k+1:,i:]=(B[k+1:,i:]-(B[k+1:,i]*a%p)[:,None]*B[k:k+1,i:])%p
        k+=1
    return k

def main():
    X=json.load(open('packet_18_two_high_scout_result.json'))['rank7_extensions'][0]
    ex=X['extension'];q,L=list(D.GG.items())[ex]
    L0=[*D.L0.values(),*L]
    K=P.basis([t for t,*_ in L0]);assert len(K)==7
    da,db,dc=P.ds;na,nb,nc=P.ZZ.shape;cnt=0;best=None;O=[];hist=Counter()
    Pairs=[np.array(p,dtype=np.int64) for p in AC]
    True_F=P.ZZ.transpose(1,0,2).reshape(nb,na*nc)
    for p,a,c in L:
        if list(p) not in X['vectors']:continue
        j0=next(i for i,v in enumerate(c) if v)
        T=[*(np.outer(c,y).ravel() for y in np.eye(da,dtype=np.int64)),
               *(np.outer(z,a).ravel() for i,z in enumerate(np.eye(dc,dtype=np.int64)) if i!=j0)]
        TK=[P.quotient(t,K) for t in T]
        G=[P.quotient(t,K) for t in D.B]
        e=next(x for x in G if any(x));i=next(i for i,x in enumerate(e) if x)
        b=np.array([v[i]*e[i]%3 for v in G],dtype=np.int64)
        iA,iB,iC=bal(a,na),bal(b,nb),bal(c,nc)
        rawL=[(t,u,v) for t,u,v in L0 if t!=p]
        allbs=[]
        for U in combinations(rawL,6):
            UT=[p,*[t for t,*_ in U]]
            if len(P.basis(UT))==7:allbs.append((U,UT))
        print('base',a,c,'pair_basis_count',len(allbs),flush=True)
        for t in zeros_affine(TK,e):
            tau=t@mat(T)%3
            ca=bal(t[:da],na);cc=bal([*t[da:da+j0],0,*t[da+j0:]],nc)
            TT=(mat(D.B)-b[:,None]*tau[None,:])%3
            for U,UT in allbs:
                AA=mat([subsolve(z,UT) for z in TT]);assert not any(not np.any(AA[:,k]) for k in range(1,7))
                b1=bal(AA[:,0],nb)
                it=[(iA+3*ca,iB+3*b1,iC+3*cc),(iA,iB,iC),*((bal(a0,na),bal(AA[:,k],nb),bal(c0,nc)) for k,(_,a0,c0) in enumerate(U,1))]
                high=term(*it[0])-term(*it[1]);assert not (high%3).any()
                Num=high//3+sum(term(*x) for x in it[2:])
                carry=P.ZZ-Num;assert not (carry%3).any();carry//=3
                if cnt<=200 or best is None:
                    # An optional clean term may use an old exact A/C pair
                    # but must be a true Q identity; modular lift only scouts.
                    A=[np.outer(a0,c0).ravel() for a0,b0,c0 in it];assert len(A)==8
                    E=echelon(A)
                    if len(E)==8:
                        P0=np.asarray([reduced(v,E) for v in True_F]);rankT=len(echelon(P0))
                        for pp in Pairs if rankT<=1 else ():
                            F=echelon([*A,pp])
                            if len(F)==9 and all(not reduced(v,F).any() for v in True_F):
                                FF=Matrix([*A,pp]);_,j=FF.rref();j=list(j)
                                V=Matrix(True_F[:,j])*FF[:,j].inv()/3
                                if V*FF==Matrix(True_F)/3:
                                    v=score([tuple(Q(x) for x in V[:,k]) for k in range(V.shape[1])])
                                    print('fixed A/C hit',v,flush=True)
                                    if v[0]<=8 and not v[2]:
                                        print('SUCCESS',v,flush=True)
                                        Path('packet_18_two_high_exact_lift_winner.json').write_text(json.dumps(dict(profile=v,AC=[list(map(str,g)) for g in FF.tolist()],B=[[str(x) for x in V[:,j]] for j in range(9)]),indent=2)+'\n')
                coeff=tuple(rankp(np.moveaxis(carry,j,0).reshape(carry.shape[j],-1)) for j in range(3))
                cnt+=1;hist[coeff]+=1
                s=(max(coeff),sum(coeff),int(np.count_nonzero(carry)),int(np.sum(abs(carry))))
                if best is None or s<best:
                    best=s;z=dict(score=s,carry_flattening=coeff,pair=[list(a),list(c)],
                        terms=[[list(map(int,u)) for u in g] for g in it])
                    O.append(z);print('improved',cnt,s,coeff,flush=True)
    obj=dict(extension=ex,balanced_candidates=cnt,score_hist={str(k):v for k,v in hist.items()},best=O)
    Path('packet_18_two_high_exact_lift_result.json').write_text(json.dumps(obj,indent=2,default=lambda u:int(u))+'\n')
    print(cnt,best,flush=True)
if __name__=='__main__':main()
