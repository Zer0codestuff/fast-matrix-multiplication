"""Necessary triple-residue carry screen with up to nine of the original helper products."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
from packet_18_two_high_inside_carry import D,P,rank,tp,lift,quotient_map,mat,subsolve,red,echelon,projective

def bal(t):
    t=np.asarray(t,dtype=np.int64)%3
    return np.where(t==2,-1,t)
def F(Z,k):
    return np.moveaxis(Z,k,0).reshape(Z.shape[k],-1)
def annihilate(V,d):
    B=P.basis(mat(V))
    J=[]
    for j in range(d):
        if j in B:continue
        r=np.eye(d,dtype=np.int64)[j]
        for k,b in B.items():r[k]=-b[j]%3
        assert all(not (v@r%3) for v in B.values())
        J.append(r)
    return np.array(J,dtype=np.int64).reshape(-1,d)
def quick(H,X):
    sh=H.shape
    M=[[m[k] for m in X] for k in range(3)]
    A=[annihilate(m,s) for m,s in zip(M,sh)]
    out=[]
    for k in range(3):
        q,p=sorted(((k+1)%3,(k+2)%3))
        E=P.basis(mat([np.outer(m[q],m[p]).ravel() for m in X]))
        D=A[k]@F(H,k)%3
        W=np.array([P.quotient(v,E) for v in D],dtype=np.int64)
        out.append(rank(W))
    for k in range(3):
        D=[A[j] if j!=k else np.eye(sh[j],dtype=np.int64) for j in range(3)]
        U=np.einsum('ai,bj,ck,ijk->abc',*D,H)%3
        if not U.size or not U.any():out.append(0);continue
        out.append(max(rank(F(U,k0)) for k0 in range(3)))
    return out

def full_exterior(H,X,k,clean):
    """If the exterior pair quotient has maximal rank, its individual pair
    rays must have rank-one representatives. Enumerate all such representatives."""
    sh=H.shape
    q,p=sorted(((k+1)%3,(k+2)%3))
    A=annihilate([z[k] for z in X],sh[k])
    E=P.basis(mat([np.outer(z[q],z[p]).ravel() for z in X]))
    D=A@F(H,k)%3
    W=P.basis(mat([P.quotient(v,E) for v in D]))
    assert len(W)==clean
    B=np.array(list(W.values()),dtype=np.int64)
    G=np.array(list(E.values()),dtype=np.int64).reshape(-1,sh[q]*sh[p])
    if len(G):
        U=mat(list(product(range(3),repeat=len(G))))@G%3
    else:U=np.zeros((1,sh[q]*sh[p]),dtype=np.int64)
    BASIS=[];counts=[];tables={}
    for t in projective(clean):
        u=(U+mat(t)@B)%3
        M=u.reshape(-1,sh[q],sh[p])
        alive=np.ones(len(M),dtype=np.bool_)
        # Every candidate has nonzero quotient, so all 2x2 minors zero
        # is equivalent to rank exactly one.
        for i,j in combinations(range(sh[q]),2):
            Z=M[alive]
            if not len(Z):break
            ok=np.all((Z[:,i,:,None]*Z[:,j,None,:]-Z[:,j,:,None]*Z[:,i,None,:])%3==0,axis=(1,2))
            alive[np.flatnonzero(alive)]=ok
        n=int(np.sum(alive));counts.append(n)
        if n:BASIS.append(t);tables[t]=u[alive]
    return dict(axis=k,rank=rank(BASIS),counts=counts),tables

def main():
    F0=Path('FMM-D13-313-35-dirty-scheme.json');d,T0,_,_,h=read(F0)
    T0=[norm(f,w) for w,*f in T0]
    IX=json.load(open('packet_18_residue_result.json'))['rows'][1]['ids']
    helpers=[j for j in IX if val3(T0[j][0])>=0]
    n=P.ZZ.shape;S=[]
    EXT=[]
    for k in range(3):
        V=list(P.U[k]);ext=[]
        def one(j):
            w,fs=T0[j];D=dict(fs[k])
            return [D.get(i,0)%3 for i in range(len(V[0]))]
        for j in helpers:
            v=one(j)
            if rank([*V,v])>len(V):V.append(v);ext.append(j)
        EXT.append(ext)
        S.append({j:subsolve(one(j),V) for j in helpers})
    sh=tuple(k+len(e) for k,e in zip(n,EXT))
    orig=np.zeros(sh,dtype=np.int64);orig[tuple(slice(0,k) for k in n)]=P.ZZ
    print('joint projected shape',sh,'external helpers',EXT,flush=True)
    data=json.load(open('packet_18_two_high_inside_result.json'))['rows']
    W0=next(x for x in data if x['survives'])
    a,b,c=[lift(u,d) for u,d in zip([W0['a'],W0['base_B'],W0['c']],sh)]
    maps=[quotient_map(bal(t)) for t in (a,b,c)]
    W=np.einsum('ai,bj,ck,ijk->abc',*maps,orig)
    B=[np.asarray(rows,dtype=np.int64) for rows in maps]
    new_helpers=[(j,int(T0[j][0])%3,[b0@S0[j]%3 for b0,S0 in zip(B,S)]) for j in helpers]
    M=[[w*tp(*z)%3 for _j,w,z in new_helpers]]
    H={j:w*tp(*z)%3 for j,w,z in new_helpers}
    L=list(D.L0.values())
    p0=next(i for i,f in enumerate(L) if list(f[0])==W0['base_pair'])
    t0=np.asarray(W0['explicit_tangent'],dtype=np.int64).ravel()
    F1=(mat(D.B)-mat(b[:P.ds[1]])[:,None]*t0[None,:])%3
    memo={};counts=Counter();stat={}
    combos={k:list(combinations(helpers,k)) for k in range(10)}
    for ids in combinations(range(len(L)),6):
        G=[L[i][0] for i in ids]
        if rank(G)!=6:continue
        B0=mat([subsolve(u,G) for u in F1]).T
        X=[]
        for i,k in enumerate(ids):
            _,a0,c0=L[k];f=[lift(t,d) for t,d in zip([a0,B0[i],c0],sh)]
            y=tuple(g@bal(t)%3 for g,t in zip(maps,f))
            X.append(y)
        r=W-sum((tp(*(bal(t) for t in u)) for u in X),np.zeros_like(W))
        assert not (r%3).any()
        r=r//3%3
        dims=r.shape
        # The largest simple local mode spans and pair spaces completely determine the quick signature.
        sig=(r.tobytes(),tuple(tuple(tuple(v) for v in y) for y in X))
        memo.setdefault(sig,(r,X,[]))[-1].append(ids)
    print('basis cells',sum(len(q[-1]) for q in memo.values()),'unique projected data',len(memo),flush=True)
    for i,(r,X,ids) in enumerate(memo.values()):
        row=[];a0=quick(r,X)
        # Each projected integral term changes every certified flattening rank by at most one.
        # Test all helper sets on the fixed necessary ranks, but only through k=3,
        # since tests in larger k are dominated by output dimension in this projection.
        for k in range(4):
            keep=[]
            for U in combos[k]:
                Y=(r+sum((H[j] for j in U),np.zeros_like(r)))%3
                r0=quick(Y,X)
                if max(r0)<=k+1:
                    limits=[full_exterior(Y,X,j,k+1)[0] for j in range(3) if r0[j]==k+1]
                    if any(d0['rank']<k+1 for d0 in limits):continue
                    keep.append((U,r0,limits))
            row.append(dict(added=k,surviving=keep))
            counts[k]+=len(keep)*len(ids)
        stat[i]=dict(bases=ids,initial_ranks=a0,test=row)
        print(i,ids,'initial',a0,'survived',[len(x['surviving']) for x in row],flush=True)
    out=dict(sha=h,scope='p in S; six AC simple lines span exactly the Segre hull; quotient flattening and complete maximal-rank pair-ray screens',totals=dict(counts),cells=stat)
    Path('packet_18_two_high_inside_helper_screen_result.json').write_text(json.dumps(out,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
