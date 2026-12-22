#!/usr/bin/env python3
"""Exhaustive branching on split low-rank quadratic product equations in saturated chart."""
import json
import numpy as np
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from F689_borel_pair_census import P
from F690_borel_triple_census import ambient
from F691_borel_mixed_join_census import rba,rca,rbc
from F694_koszul_secant_projector_census import echelon,inverse,nullspace,kmap,lift,tr
from F695_koszul_common_product_census import phi

def forms_data(norm,Ks,aux,proj,pro,unproj,proj_idx):
    D=norm.shape[1];t=norm.shape[-1]//6
    symix=list(combinations_with_replacement(range(D),2))
    altix=list(combinations(range(D),2))
    def all_products(ix,sym):
        a,b=tuple(np.array(g) for g in zip(*ix))
        lv=norm[:,a]@norm[:,b]%P
        rv=np.where((a!=b)[None,:,None,None],norm[:,b]@norm[:,a]%P,0)
        out=(Ks[:,None]@((lv+rv if sym else lv-rv)%P))%P
        return out.reshape(len(Ks),len(ix),2*t,3,2*t,3).transpose(0,2,4,3,5,1)
    prod=all_products(symix,True)
    fs=np.stack((prod[:,:,:,1,1],prod[:,:,:,2,0],prod[:,:,:,0,2],prod[:,:,:,0,1]-prod[:,:,:,1,2],prod[:,:,:,2,2]+prod[:,:,:,0,0],prod[:,:,:,2,1]-prod[:,:,:,1,0]))
    bs=np.stack((prod[:,:,:,0,1],prod[:,:,:,2,2],-prod[:,:,:,1,0]),axis=1).reshape(len(proj),2*t,2*t,len(symix))
    cross=np.einsum('ab,bijr->aijr',aux,bs)%P
    tensor=np.einsum('ab,bijr->aijr',unproj,bs[proj_idx])%P
    prod_out=[]
    for (u,v),rows in zip(((0,1),(0,2),(1,2)),pro):
        for row in rows:
            zs=0
            for (a,b),c in row.items():
                st=[slice(None)]*4;st[u]=a;st[v]=b
                zs=zs+c*tensor[tuple(st)]
            prod_out.extend(zs.ravel().reshape(-1,len(symix)))
    form=np.concatenate((fs.reshape(-1,len(symix)),cross.reshape(-1,len(symix)),np.array(prod_out)),axis=0)%P
    alt=all_products(altix,False).reshape(-1,len(altix))%P
    def mats(form,ix,sym):
        rows,_=echelon(list(set(tuple(int(y) for y in z) for z in form if any(z))))
        out=np.zeros((len(rows),D,D),dtype=np.int64)
        for i,(a,b) in enumerate(ix):
            if rows:
                v=[r[i] for r in rows];out[:,a,b]=v;out[:,b,a]=v if sym or a==b else [(-z)%P for z in v]
        return out
    return mats(form,symix,True),mats(alt,altix,False)

def factors(M):
    D=len(M);rows,_=echelon(M.tolist());r=len(rows)
    if not r or r>2:return None
    if r==1:return [rows[0]]
    R=np.array(rows,dtype=np.int64)
    js=echelon(R.tolist())[1];k,l=js
    a,b,c=int(M[k,k]),int(M[k,l]),int(M[l,l])
    if not a:
        assert b
        return [rows[1],list((2*b*R[0]+c*R[1])%P)]
    ds=(b*b-a*c)%P
    rt=pow(ds,(P+1)//4,P)
    if rt*rt%P!=ds:return None
    return [list((a*R[0]+(b-rt)*R[1])%P),list((a*R[0]+(b+rt)*R[1])%P)]

def desc(X,sym,alt,rr,stats,rng):
    D=len(X)
    if D<rr:stats['dimension']+=1;return []
    S=X[None]@sym@X.T[None]%P
    A=X[None]@alt@X.T[None]%P
    SF={tuple(int(y) for y in m.ravel()) for m in S if np.any(m)}
    AF={tuple(int(y) for y in m.ravel()) for m in A if np.any(m)}
    S=np.array(sorted(SF),dtype=np.int64).reshape(-1,D,D)
    A=np.array(sorted(AF),dtype=np.int64).reshape(-1,D,D)
    for ss,ms in [(True,S),(False,A)]:
        if len(ms):
            extra=(rng.integers(0,P,size=(8,len(ms)),dtype=np.int64)@ms.reshape(len(ms),-1)%P).reshape(-1,D,D)
            for m in np.vstack((ms,extra)):
                rk=len(echelon(m.tolist())[1])
                if D-(rk+int(ss))//2<rr:
                    stats['symmetric' if ss else 'alternating']+=1;return []
    best=None
    for m in S:
        fs=factors(m)
        if fs is not None:
            cc=[]
            for f in fs:
                H=np.array(nullspace([f],D),dtype=np.int64)
                if H.size:cc.append(H@X%P)
            ns=len(set(tuple(z.ravel()) for z in cc))
            if best is None or ns<len(best):best=cc
            if ns==1:break
    if best is None:
        stats['open']+=1;return [X.tolist()]
    oo=[];seen=set()
    for B in best:
        key=tuple(B.ravel())
        if key in seen:continue
        seen.add(key)
        oo.extend(desc(B,sym,alt,rr,stats,rng))
    return oo

def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json')); camp=xs['candidates']; amb,es=ambient(t)
    old=json.load(open(f'F696_koszul_closed_product_census_t{t}_result.json'))
    rr=3*t;target=[(2*i+j,t*j+w,t*i+w) for i,j,w in product(range(2),range(2),range(t))]
    ells=[(1,0,0,1),(1,1,1,2),(0,1,1,1),(1,-1,2,1),(2,0,0,1),(1,0,1,1),(1,1,0,1)]
    Ks=np.array([kmap(t,target,h) for h in ells],dtype=np.int64)
    Is=np.array([inverse(K.tolist()) for K in Ks],dtype=np.int64)
    proj=[z for h in ells for z in phi(h)]
    aux=np.array(nullspace(list(map(list,zip(*proj))),len(proj)),dtype=np.int64)
    proj_idx=echelon(list(map(list,zip(*proj))))[1]
    unproj=np.array(inverse([proj[i] for i in proj_idx]),dtype=np.int64)
    rng=np.random.default_rng(90714)
    hist=Counter(); sur=[]
    for i,j,k,dim,_,_,_,_,_,path in old["survivors"]:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es));basis=lift(t,pro);assert len(basis)==dim
        mats=np.array([[kmap(t,v,h) for v in basis] for h in ells],dtype=np.int64)
        norm=Is[:,None]@mats%P;trs=np.trace(norm,axis1=-2,axis2=-1)%P
        N=np.array(nullspace(((trs[1:]-trs[0])%P).tolist(),len(basis)),dtype=np.int64)
        D=len(N)
        norm=np.einsum('di,hiuv->hduv',N,norm)%P
        S,A=forms_data(norm,Ks,aux,proj,pro,unproj,proj_idx)
        stats=Counter()
        B=desc(np.eye(D,dtype=np.int64),S,A,rr,stats,rng)
        hist.update(stats)
        if B:sur.append((i,j,k,dim,D,path,[((np.array(u,dtype=np.int64)@N)%P).tolist() for u in B]))
    print(json.dumps({'t':t,'hist':hist,'survivors':sur},indent=2))
if __name__=='__main__':main(4)
