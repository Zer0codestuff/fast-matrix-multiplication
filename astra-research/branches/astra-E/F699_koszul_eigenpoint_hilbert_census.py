#!/usr/bin/env python3
"""Rank-one eigenpoint equations in Sym² of a saturated Koszul algebra."""
import json
import numpy as np
from itertools import product,combinations_with_replacement
from collections import Counter
from F689_borel_pair_census import P
from F690_borel_triple_census import ambient
from F691_borel_mixed_join_census import rba,rca,rbc
from F694_koszul_secant_projector_census import echelon,inverse,nullspace,kmap,lift,tr
from F695_koszul_common_product_census import phi

class Rank:
    def __init__(self):self.R={}
    def row(self,b):
        b={j:int(v)%P for j,v in enumerate(b) if v%P}
        while b:
            j=min(b);z=b[j]
            if j not in self.R:
                inv=pow(z,-1,P);self.R[j]={i:v*inv%P for i,v in b.items()};return
            for i,v in self.R[j].items():
                s=(b.get(i,0)-z*v)%P
                if s:b[i]=s
                elif i in b:del b[i]

def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json')); camp=xs['candidates']; amb,es=ambient(t)
    old=json.load(open(f'F698_koszul_low_rank_branch_t{t}_result.json'))
    rr=3*t;target=[(2*i+j,t*j+w,t*i+w) for i,j,w in product(range(2),range(2),range(t))]
    ells=[(1,0,0,1),(1,1,1,2),(0,1,1,1),(1,-1,2,1),(2,0,0,1),(1,0,1,1),(1,1,0,1)]
    Ks=np.array([kmap(t,target,h) for h in ells],dtype=np.int64)
    Is=np.array([inverse(K.tolist()) for K in Ks],dtype=np.int64)
    proj=[z for h in ells for z in phi(h)]
    proj_idx=echelon(list(map(list,zip(*proj))))[1]
    unproj=np.array(inverse([proj[i] for i in proj_idx]),dtype=np.int64)
    hist=Counter(); sur=[];saved=[]
    for i,j,k,dim,dd,path,branches in old["survivors"]:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es));basis=lift(t,pro);assert len(basis)==dim
        mats=np.array([[kmap(t,v,h) for v in basis] for h in ells],dtype=np.int64)
        norm=Is[:,None]@mats%P
        for ip,X in enumerate(branches):
            X=np.array(X,dtype=np.int64);D=len(X);J=list(combinations_with_replacement(range(D),2));n=len(J)
            R=Rank()
            U={e:X[:,i] for i,g in enumerate(basis) for e in g if np.any(X[:,i])}
            ni=np.zeros(D,dtype=np.int64)
            a,b=(np.array(q) for q in zip(*J));nod=(a!=b)
            def col(p,q):
                x,y=U.get(p,ni),U.get(q,ni)
                return (x[a]*y[b]+nod*x[b]*y[a])%P
            ps=list(U)
            for x,y in combinations_with_replacement(ps,2):
                v=col(x,y)
                for d in [0,1]:
                    l=list(x);r=list(y);l[d],r[d]=r[d],l[d];z=col(tuple(l),tuple(r));R.row(v-z)
            before=n-len(R.R)
            if before<rr:hist['rankone']+=1;saved.append([i,j,k,ip,D,before]);continue
            if D>rr:
                hist['larger_open']+=1;sur.append([i,j,k,ip,D,before,before]);continue
            local=np.einsum('di,hiuv->hduv',X,norm)%P
            prod=Ks[:,None,None]@((local[:,:,None]@local[:,None])%P)%P
            # Reconstruct the common product for the already isotropic retained branch.
            uv=prod.reshape(len(ells),D,D,2*t,3,2*t,3)
            bs=np.stack((uv[:,:,:,:,0,:,1],uv[:,:,:,:,2,:,2],-uv[:,:,:,:,1,:,0]),axis=1).reshape(len(proj),D,D,2*t,2*t)
            tensor=np.einsum('ab,bxyij->axyij',unproj,bs[proj_idx])%P
            bx=echelon(X.tolist())[1];I=np.array(inverse(X[:,bx].tolist()),dtype=np.int64)
            tx=np.array([tensor[e[0],:,:,e[1],e[2]] for e in [basis[z][0] for z in bx]],dtype=np.int64)
            tab=np.einsum('ixy,ij->jxy',tx,I)%P
            check=np.einsum('jxy,ji->ixy',tab,X)%P
            # Safe: if product doesn't land in branch, only apply the components
            # on its coordinate pivots; every true subalgebra contained here does.
            for f in range(D):
                for x,y in product(range(D),repeat=2):
                    row=np.zeros(n,dtype=np.int64)
                    for z,(u,v) in enumerate(J):
                        row[z]+=tab[x,f,u]*int(y==v)-int(x==u)*tab[y,f,v]
                        if u!=v:row[z]+=tab[x,f,v]*int(y==u)-int(x==v)*tab[y,f,u]
                    R.row(row)
            after=n-len(R.R)
            if after<rr:hist['eigenpoint']+=1;saved.append([i,j,k,ip,D,before,after]);continue
            hist['survive']+=1;sur.append([i,j,k,ip,D,before,after])
    print(json.dumps({'t':t,'hist':hist,'logs':saved,'survivors':sur},indent=2))
if __name__=='__main__':main(4)
