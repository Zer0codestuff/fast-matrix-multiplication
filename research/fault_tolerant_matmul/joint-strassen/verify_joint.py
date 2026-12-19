"""Reproduce the exact Strassen selector, exterior capacity and rank-one locus."""
from strassen import *
from collections import Counter
import json
from itertools import product,combinations
def det(A):
    a=[list(map(F,r)) for r in A];n=len(a);s=F(1)
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]),None)
        if k is None:return F(0)
        if k!=i:a[k],a[i]=a[i],a[k];s=-s
        r=a[i][i];s*=r
        for j in range(i+1,n):
            c=a[j][i]/r
            if c:a[j]=[x-c*y for x,y in zip(a[j],a[i])]
    return s
matrix_words=[tuple(i for row in z for i in row) for z in D]
A=list(zip(*matrix_words));has_unit=next(J for J in combinations(range(16),7) if abs(det([A[j] for j in J]))==1)
fis=((2,5),(3,6))
ua=[U[i] for j in fis for i in j]
assert abs(det(ua))==1 and sorted(fis[0]+fis[1])==[2,3,5,6]
bits=[1,2]
for j,C in zip(bits,fis):
    assert tuple(i for i,v in enumerate(V) if v[j])==C
    assert all(abs(V[i][j])==1 for i in C)
    w=[W[i] for i in C]
    assert any(abs(w[0][i]*w[1][k]-w[0][k]*w[1][i])==1 for i,k in combinations(range(4),2))
def term(H,x,y):
    # x,y are row and column of a 2^h-by-2^h coefficient matrix.
    z=1
    for i,v in enumerate(H):
        d=len(H)-i-1;z*=v[((x>>d)&1)*2+((y>>d)&1)]
        if not z:return 0
    return z
def product_tensor(h):
    n=2**h;fac=[]
    for inds in product(range(7),repeat=h):
        m=[ [ (a*n+b,q) for a,b in product(range(n),repeat=2) if (q:=term([M[i] for i in inds],a,b)) ] for M in (U,V,W)]
        fac.append(m)
    got={}
    for u,v,w in fac:
        for i,a in u:
            for j,b in v:
                for k,c in w:
                    q=(i,j,k);got[q]=got.get(q,0)+a*b*c
    d={(n*i+j,n*j+k,n*i+k) for i,j,k in product(range(n),repeat=3)}
    assert all(got.get(k,0)==1 for k in d) and all(v==int(k in d) for k,v in got.items())
    return n**6
def rank2(M,p):
    return any((M[a][c]*M[b][d]-M[a][d]*M[b][c])%p for a,b in combinations(range(4),2) for c,d in combinations(range(4),2))
def finite_locus(p):
    rank1=[]
    for x in product(range(p),repeat=7):
        if not any(x) or next(a for a in x if a)!=1:continue
        M=matrix(x)
        if not rank2(M,p):rank1.append(x)
    assert rank1==sorted(tuple(int(i==j) for i in range(7)) for j in range(7))
    return len(rank1)
def needle(h):
    n=2**h
    groups=[[tuple(fis[j][k] for j,k in zip(path,side)) for side in product((0,1),repeat=h)] for path in product((0,1),repeat=h)]
    allterms=list(itertools.chain(*groups));assert len(set(allterms))==n*n
    for path,g in zip(product((0,1),repeat=h),groups):
        assert len(g)==n and all(all(V[i][bits[j]] for i,j in zip(I,path)) for I in g)
    choices={}
    for s in range(1,n+1):
        kept=[t for support in groups for t in support[:s]]
        assert len(kept)==n*s and len(set(kept))==n*s
        choices[s]=len(kept)
    return dict(n=n,groups=len(groups),terms_per_group=n,selected_basis_size=n*n,demonstrated_ranks=choices)
if __name__=='__main__':
    data=dict(independent_original_dyad_unit_minor=list(has_unit),base_left_selector_det=int(det(ua)),right_selectors=[{'B':'B12','term_ids_1based':[3,6]},{'B':'B21','term_ids_1based':[4,7]}],tensor_coefficient_checks={2**h:product_tensor(h) for h in (1,2,3)},finite_original_rank_one_lines={p:finite_locus(p) for p in (2,3,5)},fiber_expansions={2**h:needle(h) for h in range(1,7)},exact_joint_lower_example={'n':128,'data_products':7**7,'faults':32,'extra':2*128*32,'protected_products':7**7+2*128*32})
    print(json.dumps(data,indent=2))
