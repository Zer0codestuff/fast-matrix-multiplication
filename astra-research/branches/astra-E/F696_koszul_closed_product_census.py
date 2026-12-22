#!/usr/bin/env python3
"""Saturated Koszul subspaces share a multiplication under all projections; width4."""
import json, random
import numpy as np
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from F689_borel_pair_census import P
from F690_borel_triple_census import ambient
from F691_borel_mixed_join_census import rba,rca,rbc
from F694_koszul_secant_projector_census import echelon,inverse,nullspace,kmap,lift,tr

def phi(h):
    i=next(i for i in range(4) if h[i]);ns=[j for j in range(4) if j!=i]
    return [[int(j==a) if j!=i else -h[a]*pow(h[i],-1,P)%P for j in range(4)] for a in ns]

def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json')); camp=xs['candidates']; amb,es=ambient(t)
    old=json.load(open(f"F695_koszul_common_product_census_t{t}_result.json"))
    xs["survivors"]=[(i,j,k,dim,path) for i,j,k,dim,_,_,_,_,_,path in old["survivors"]]
    rr=3*t;target=[(2*i+j,t*j+w,t*i+w) for i,j,w in product(range(2),range(2),range(t))]
    ells=[(1,0,0,1),(1,1,1,2),(0,1,1,1),(1,-1,2,1),(2,0,0,1),(1,0,1,1),(1,1,0,1)]
    Ks=np.array([kmap(t,target,h) for h in ells],dtype=np.int64)
    Is=np.array([inverse(K.tolist()) for K in Ks],dtype=np.int64)
    proj=[z for h in ells for z in phi(h)]
    aux=np.array(nullspace(list(map(list,zip(*proj))),len(proj)),dtype=np.int64)
    proj_idx=echelon(list(map(list,zip(*proj))))[1]
    unproj=np.array(inverse([proj[i] for i in proj_idx]),dtype=np.int64)
    rng=np.random.default_rng(79514)
    def mix(forms,D,idx,sym):
        N=len(idx)
        forms=np.array(forms,dtype=np.int64).reshape(-1,N)
        uniq=list(set(tuple(int(y) for y in x) for x in forms if any(x)))
        fs,_=echelon(uniq)
        if not fs:return 0,0,None
        fs=np.array(fs,dtype=np.int64)
        maxrk=-1
        for co in np.vstack((np.eye(len(fs),dtype=np.int64),rng.integers(0,P,size=(24,len(fs)),dtype=np.int64))):
            a=co@fs%P
            M=np.zeros((D,D),dtype=np.int64)
            for (i,j),v in zip(idx,a):
                M[i,j]=v
                if i!=j:M[j,i]=v if sym else -v%P
            rk=len(echelon(M.tolist())[1])
            if rk>maxrk:maxrk=rk; witness=M.tolist()
            if D-(maxrk+int(sym))//2<rr:break
        return maxrk,len(fs),witness
    hist=Counter();survs=[];logs=[]
    for i,j,k,dim,path in xs['survivors']:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es));basis=lift(t,pro);assert len(basis)==dim
        assert all(not(set(g)&set(target)) or set(g)<=set(target) for g in basis) and set(target)<=set(i for g in basis for i in g)
        mats=np.array([[kmap(t,v,h) for v in basis] for h in ells],dtype=np.int64)
        norm=Is[:,None]@mats%P
        trs=np.trace(norm,axis1=-2,axis2=-1)%P
        N=np.array(nullspace(((trs[1:]-trs[0])%P).tolist(),len(basis)),dtype=np.int64)
        D=len(N)
        if D<rr:hist['trace']+=1;logs.append((i,j,k,dim,D,'trace'));continue
        norm=np.einsum('di,hiuv->hduv',N,norm)%P
        symix=list(combinations_with_replacement(range(D),2))
        altix=list(combinations(range(D),2))
        def all_products(ix,sym):
            a,b=tuple(np.array(g) for g in zip(*ix))
            lv=norm[:,a]@norm[:,b]%P
            rv=np.where((a!=b)[None,:,None,None],norm[:,b]@norm[:,a]%P,0)
            out=(Ks[:,None]@((lv+rv if sym else lv-rv)%P))%P
            return out.reshape(len(ells),len(ix),2*t,3,2*t,3).transpose(0,2,4,3,5,1)
        prod=all_products(symix,True)
        fs=np.stack((prod[:,:,:,0,0],prod[:,:,:,1,1],prod[:,:,:,2,0],prod[:,:,:,0,2],prod[:,:,:,0,1]-prod[:,:,:,1,2],prod[:,:,:,2,2]+prod[:,:,:,0,0],prod[:,:,:,2,1]-prod[:,:,:,1,0]))
        # True Koszul constraints: row2 col2 = a1, row0 col0 = -a1.
        bs=np.stack((prod[:,:,:,0,1],prod[:,:,:,2,2],-prod[:,:,:,1,0]),axis=1).reshape(len(proj),2*t,2*t,len(symix))
        cross=np.einsum('ab,bijr->aijr',aux,bs)%P
        # row0 col0 is allowed, so drop it from fs; row1 col1 is the only explicit diagonal zero in this ordering.
        tensor=np.einsum('ab,bijr->aijr',unproj,bs[proj_idx])%P
        prod_out=[]
        for (u,v),rows in zip(((0,1),(0,2),(1,2)),pro):
            w=3-u-v
            for row in rows:
                zs=0
                for (a,b),c in row.items():
                    st=[slice(None)]*4;st[u]=a;st[v]=b
                    zs=zs+c*tensor[tuple(st)]
                prod_out.extend(zs.ravel().reshape(-1,len(symix)))
        trace2=np.trace(all_products(symix,True).transpose(0,5,1,3,2,4).reshape(len(ells),len(symix),6*t,6*t)@Is[:,None],axis1=-2,axis2=-1)%P
        form=np.concatenate((fs[1:].reshape(-1,len(symix)),cross.reshape(-1,len(symix)),np.array(prod_out),trace2[1:]-trace2[0]),axis=0)%P
        sy,syd,sw=mix(form,D,symix,True)
        if D-(sy+1)//2<rr:hist['sym']+=1;logs.append((i,j,k,dim,D,'sym',sy,syd,sw));continue
        prod=all_products(altix,False)
        al,ald,aw=mix(prod.reshape(-1,len(altix))%P,D,altix,False)
        if D-al//2<rr:hist['comm']+=1;logs.append((i,j,k,dim,D,'comm',al,ald,aw));continue
        hist['survive']+=1;survs.append((i,j,k,dim,D,sy,syd,al,ald,path))
    print(json.dumps({'t':t,'hist':hist,'logs':logs,'survivors':survs},indent=2))
if __name__=='__main__':main(4)
