"""Atom 561: finite residue/lift test of three quadratic poles and two clean products."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from verify_tensor import read
from packet_18_saturated_segre_lifts import smith
from packet_six_tangent_rank import projective,echelon
from packet_six_hensel import coordinates as cin

ids=[3,96,207,278,283]
p=3
def tensor(V):return np.einsum('i,j,k->ijk',*V)
def mat(V):return np.array(V,dtype=np.int64)%3
def basis(A):return {next(i for i,v in enumerate(r) if v):r for r in echelon(mat(A))}
def red(v,R):
    z=np.array(v,dtype=np.int64)%3
    for j,r in R.items():
        w=z[j]
        if w:z=(z-w*np.asarray(r,dtype=np.int64))%3
    return z
def rank(A):return len(basis(A))
def kernel(A,n):
    R=basis(A);O=[]
    for j in range(n):
        if j in R:continue
        v=np.zeros(n,dtype=np.int64);v[j]=1
        for k,r in R.items():v[k]=-r[j]%3
        assert not (mat(A)@v%3).any()
        O.append(v)
    return O
def bal(v):
    v=np.asarray(v,dtype=np.int64)%3
    return np.where(v==2,-1,v)
def coordinates(A,B):return mat(cin(tuple(map(int,A)),[tuple(map(int,f)) for f in B]))
def evec(V,k,i):
    F=list(V);F[k]=np.eye(len(F[k]),dtype=np.int64)[i]
    return tensor(F).ravel()
def init():
    S,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    sh=tuple(S[k]*S[(k+1)%3] for k in range(3));G=[];R=[]
    for k,n in enumerate(sh):
        V=[dict(T[j][k+1]) for j in ids]
        P=[[f.get(i,0) for f in V] for i in range(n)]
        s,B,C=smith(P);G.append(B)
        R.append([[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))])
        assert all(P[i][j]==sum(R[k][j][h]*B[h][i] for h in range(len(B))) for i in range(n) for j in range(len(V)))
    Z0=sum(int(T[j][0]*9)*tensor([R[k][r] for k in range(3)]) for r,j in enumerate(ids))
    return Z0,G,sha
def main():
    Z,G,sha=init(); sh=Z.shape
    print('atom support',ids,'compact',sh,flush=True)
    stats=[]
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        F=np.moveaxis(Z,[k,q,p],[0,1,2]).reshape(sh[k],-1)%3
        R=basis(F);L=[]
        for a,b in product(projective(sh[q]),projective(sh[p])):
            x=mat(np.outer(a,b).ravel())
            if not red(x,R).any():L.append((x,mat(a),mat(b)))
        print(k,'residue flatten',len(R),'Segre',len(L),'span',rank([z[0] for z in L]),flush=True)
        stats.append((k,F,R,L))
    Out=dict(sha=sha,slot_ids=ids,dims=sh,all_residue_ranks=[len(u[2]) for u in stats],case='three quadratic poles, two integral helpers',
             segre=[dict(axis=k,points=len(L),span=rank([z[0] for z in L])) for k,F,R,L in stats])
    if max(map(lambda t:len(t[2]),stats))>3:
        Out.update(excluded_by_flattening=True)
    for k,F,R,L in stats:
        if len(R)!=3:continue
        if rank([a for a,*_ in L])<3:
            Out.update(excluded_by_segre_axis=k);break
        q,p=(k+1)%3,(k+2)%3
        hist=Counter();wins=[]
        for U in combinations(L,3):
            X=[t[0] for t in U]
            if rank(X)!=3:continue
            BB=mat([coordinates(t,X) for t in F]).T
            W=[]
            for j,(_,a,b) in enumerate(U):
                S=[None]*3;S[k]=bal(BB[j]);S[q]=bal(a);S[p]=bal(b);W.append(S)
            Z1=Z-sum(tensor(t) for t in W)
            assert not (Z1%3).any()
            Y=Z1//3%3
            # Normalize each factor in first and second axes at residue pivot
            # using unit coefficients; affects only scalar gauge.
            labels=[(j,k,i) for j,t in enumerate(W) for k,r in enumerate(t) for i in range(len(r))
                    if k==2 or i!=np.flatnonzero(r)[0]]
            J=mat([evec(W[j],k,i) for j,k,i in labels]);E=basis(J)
            if red(Y.ravel(),E).any():
                hist['no_mod9']+=1;continue
            hist['passes_mod9']+=1
            keep=[]
            for j,f in enumerate(J):
                if rank([*J[keep,:],f])>len(keep):keep.append(j)
            x=np.zeros(len(labels),dtype=np.int64);x[keep]=coordinates(Y.ravel(),J[keep,:])
            K=kernel(J.T,len(labels))
            wins.append(dict(primitive_residue_factors=[[list(map(int,r)) for r in t] for t in W],
                             mod9_delta=x.tolist(),mod9_kernel=[r.tolist() for r in K],labels=labels))
        print('exhausted bases axis',k,dict(hist),flush=True)
        Out.update(axis=k,histogram=dict(hist),liftable_cases=wins)
        break
    Path('packet_561_three_dirty_result.json').write_text(json.dumps(Out,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
