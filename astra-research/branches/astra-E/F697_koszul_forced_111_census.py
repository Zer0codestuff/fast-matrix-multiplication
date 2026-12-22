#!/usr/bin/env python3
"""Force ambient E111 into hyperplanes via large rank-two alternating ideals, then prolong."""
import json
import numpy as np
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from F689_borel_pair_census import P
from F690_borel_triple_census import ambient
from F691_borel_mixed_join_census import rba,rca,rbc
from F694_koszul_secant_projector_census import echelon,inverse,nullspace,kmap,lift,tr

def annih(E):
    return nullspace(E,len(E[0]))
def proctr(t,groups,E,deg):
    dims=(4,2*t,2*t)
    bk=[list(combinations_with_replacement(range(d),r)) for d,r in zip(dims,deg)]
    inds=[{v:i for i,v in enumerate(x)} for x in bk]
    offsets=[len(bk[1])*len(bk[2]),len(bk[2]),1]
    n=len(bk[0])*len(bk[1])*len(bk[2])
    E=np.array(E,dtype=np.int64)
    A=np.zeros((n,len(E)),dtype=np.int64)
    # First impose (111) along any one selection of variables. Iterate sparse dual pullbacks.
    gs={z:k for k,g in enumerate(groups) for z in g}
    sr=[list(combinations_with_replacement(range(d),r-1)) for d,r in zip(dims,deg)]
    C=product(*sr)
    base=echelon(E.tolist())[1]; Ib=np.array(inverse(E[:,base].tolist()),dtype=np.int64)
    k=len(E); R=np.zeros((k,len(groups)),dtype=np.int64)
    R[:,:]=Ib@E%P
    piv=[]
    pro=[]
    seen=set()
    for mon in C:
        js={}
        for p,(i,j,l) in enumerate(product(*dims_to_ranges(dims))):
            a=0
            for z,c in enumerate((i,j,l)):a+=inds[z][tuple(sorted(mon[z]+(c,)))]*offsets[z]
            js[(i,j,l)]=a
        # coefficient vector on pqr lies in E after collapsing group-equal entries
        for z,a in js.items():
            w=gs.get(z)
            if w is None:
                pro.append({a:1})
            elif w not in base or z!=groups[w][0]:
                row={a:1}
                for idx,b in enumerate(base):
                    c=int(R[idx,w])
                    if not c:continue
                    y=js[groups[b][0]]
                    row[y]=(row.get(y,0)-c)%P
                    if not row[y]:row.pop(y)
                if row:pro.append(row)
    from F689_borel_pair_census import count_rank
    return n-count_rank(pro)
def dims_to_ranges(ds):return list(map(range,ds))
def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json')); camp=xs['candidates']; amb,es=ambient(t)
    old=json.load(open(f'F696_koszul_closed_product_census_t{t}_result.json'))
    rr=3*t;target=[(2*i+j,t*j+w,t*i+w) for i,j,w in product(range(2),range(2),range(t))]
    ells=[(1,0,0,1),(1,1,1,2),(0,1,1,1),(1,-1,2,1),(2,0,0,1),(1,0,1,1),(1,1,0,1)]
    Ks=np.array([kmap(t,target,h) for h in ells],dtype=np.int64)
    Is=np.array([inverse(K.tolist()) for K in Ks],dtype=np.int64)
    hist=Counter();survs=[];logs=[]
    for i,j,k,dim,_,_,_,_,_,path in old["survivors"]:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es));basis=lift(t,pro);assert len(basis)==dim
        assert all(not(set(g)&set(target)) or set(g)<=set(target) for g in basis) and set(target)<=set(i for g in basis for i in g)
        mats=np.array([[kmap(t,v,h) for v in basis] for h in ells],dtype=np.int64)
        norm=Is[:,None]@mats%P;trs=np.trace(norm,axis1=-2,axis2=-1)%P
        N=np.array(nullspace(((trs[1:]-trs[0])%P).tolist(),len(basis)),dtype=np.int64)
        D=len(N)
        norm=np.einsum('di,hiuv->hduv',N,norm)%P
        ix=list(combinations(range(D),2))
        a,b=tuple(np.array(g) for g in zip(*ix))
        prod=(norm[:,a]@norm[:,b]-norm[:,b]@norm[:,a])%P
        forms,_=echelon(list(set(tuple(int(y) for y in z) for z in prod.transpose(0,2,3,1).reshape(-1,len(ix)) if any(z))))
        options=[]
        if D==rr+1:
            eq=[]
            for v in forms:
                M=np.zeros((D,D),dtype=np.int64)
                for (a,b),c in zip(ix,v):M[a,b]=c;M[b,a]=-c%P
                R,p=echelon(M.tolist());assert len(R)==2
                eq.extend(nullspace(R,D))
            L=nullspace(eq,D)
            if not L:hist["nohyper"]+=1;logs.append((i,j,k,dim,D,'nohyper'));continue
            if len(L)==1:options.append(np.array(nullspace(L,D),dtype=np.int64)@N%P)
            else:options.append(N)
        else:options.append(N)
        ds=[(2,1,1),(1,2,1),(1,1,2),(2,2,1),(2,1,2),(1,2,2),(2,2,2),(3,2,1),(3,1,2),(2,3,1),(2,1,3)]
        E=options[0]
        v=[]
        for d in ds:
            z=proctr(t,basis,E,d);v.append(z)
            if z<rr:
                hist['prolong']+=1;logs.append((i,j,k,dim,D,'prolong',d,z,E.tolist()));break
        else:
            hist['survive']+=1;survs.append((i,j,k,dim,D,len(E),v,path,E.tolist()))
    print(json.dumps({'t':t,'hist':hist,'logs':logs,'survivors':survs},indent=2))
if __name__=='__main__':main(4)
