#!/usr/bin/env python3
"""Single scalar-slot chart, local kernel projection, and a native F3 correction."""
from itertools import product,permutations
import json
from transvection_test import F
from common_all_fields_test import kernel,add
from full_linear_test import native,build
def lower_chart(p):
    rows=[];names=set()
    for r,c in product(permutations(range(3)),repeat=2):
        vs=[('r',r),('c',c)]
        if r[0]==c[0]:vs.append(('s',r[1:],c[1:]))
        names.update(vs);rows.append((vs,int(c==(r[1],r[2],r[0]))))
    ids={v:j for j,v in enumerate(sorted(names))}
    D={};no=False
    for vs,t in rows:
        a=[0]*(len(ids)+1);a[-1]=t
        for v in vs:a[ids[v]]=1
        for j in range(len(a)):
            b=a[j]
            if not b:continue
            if j==len(ids):no=True;break
            if j in D:a=[(x-b*y)%p for x,y in zip(a,D[j])]
            else:D[j]=[x*pow(b,-1,p)%p for x in a];break
        if no:break
    assert no
    return dict(p=p,labels=3,coefficients=len(rows),scalar_slots=1,variables=len(ids),inconsistent=no)
def kernel_test(F):
    n=3;T={}
    for i,j,k in product(range(n),repeat=3):
        add(F,T,{((i,j,k),(j,k,i)):1});add(F,T,{((i,j,k),(i,k,j)):1})
    S={};parts=0
    for (r,c),a in T.items():
        R,rp=kernel(F,n,r);C,cp=kernel(F,n,c);parts+=rp*cp
        add(F,S,{(x,y):F.m(w,z) for (x,w),(y,z) in product(R.items(),C.items())},a)
    assert S==T
    return dict(q=F.q,coefficients=n**6,two_plane_basis_pairs=parts)
def correction():
    F0=F(3);n=3;Ts=build(F0,n);m=native(F0,n);r=len(Ts)
    M=[0]*(n**4)
    for u,v,a in Ts:
        for x,y,b in Ts:
            for i,j,k,l in product(range(n),repeat=4):
                z=n*n*(n*i+j)+n*k+l
                M[z]=F0.s(M[z],F0.m(a,b,u[i],x[j],v[k],y[l]))
    assert M==[int(i==k and j==l) for i,j,k,l in product(range(n),repeat=4)]
    assert r*r==len({(u,v,x,y) for u,v,a in Ts for x,y,b in Ts})
    return dict(q=3,n=3,terms=r*r,coefficients=n**4,full_nonzero=True,
                one_pair_generators=m['generator_checks'])
if __name__=='__main__':
    print(json.dumps(dict(obstruction=[lower_chart(p) for p in (2,3,5,7)],
                          local_kernels=[kernel_test(f) for f in (F(3),F(2,(1,1,1)),F(5),F(7))],
                          full_pairing_correction=correction()),indent=2))
