#!/usr/bin/env python3
"""Exhaust symbolic crossing and diagonal coefficients, plus M2(Z) data."""
from itertools import product,combinations
from random import Random
from collections import Counter
import json
from pathlib import Path
gen=Random(3112026)
def assemble(shape,lines,activation):
    n=len(shape); k=len(lines); q=len(lines[0]); w=q+2
    labels=[dict((v,l) for l,v in enumerate(L)) for L in lines]
    GL=[];GR=[]
    for v in shape:
        l=[];r=[]
        for j,L in enumerate(labels):
            lane=L.get(v)
            if lane is not None:l.append((j,lane,1));r.append((j,lane,1))
            elif activation(j,v):l.append((j,q,-1));r.append((j,q,1))
        GL.append(l);GR.append(r)
    GL.append([(j,q,1) for j in range(k)]);GR.append(GL[-1])
    D={}
    def classify(i,j):
        if i==j:return 'own'
        inter=tuple(set(labels[i])&set(labels[j]))
        assert len(inter)<=1
        return inter[0] if inter else 'disjoint'
    for i,Li in enumerate(lines):
        dl=[];dr=[]
        for j in range(k):
            typ=classify(i,j)
            if typ=='own':l=q+1;c=1
            elif typ=='disjoint':l=q;c=sum(activation(j,v) for v in Li)-1
            else:
                l=labels[j][typ]; c=-1
                assert sum(activation(j,v) for v in Li if v!=typ)==1
            if c:dl.append((j,l,c));dr.append((j,l,1))
        GL.append(dl);GR.append(dr)
        D[i]=[shape.index(v) for v in Li]+[n,n+1+i]
    B=[]
    counted=0
    for i,pal in D.items():
        terms=Counter()
        for g in pal:
            for (j,a,c),(h,b,d) in product(GL[g],GR[g]):
                terms[j,a,h,b]+=c*d
        for ell in range(w):
            assert terms[i,ell,i,ell]==1
            terms[i,ell,i,ell]-=1
        bank={e:-c for e,c in terms.items() if c}
        assert all(j!=h for j,a,h,b in bank)
        assert all(abs(c)==1 for c in bank.values()) if w==4 else True
        if w==4:
            actual=Counter((j,h) for j,a,h,b in bank)
            for j,h in product(range(k),repeat=2):
                if j==h:want=0
                else:
                    t,u=classify(i,j),classify(i,h)
                    want=4 if t=='own' or u=='own' or t!=u and 'disjoint' not in (t,u) else 0
                assert actual[j,h]==want
        counted+=k*k*w*w
        B.append(bank)
    inputs={(j,l,z):tuple(gen.randrange(-3,4) for a in range(4)) for j,l,z in product(range(k),range(w),range(2))}
    def plus(xs):
        a,b,c,d=0,0,0,0
        for u,v,w,x in xs:a+=u;b+=v;c+=w;d+=x
        return (a,b,c,d)
    scale=lambda a,x:tuple(a*b for b in x)
    MM=lambda a,b:tuple(sum(a[2*i+h]*b[2*h+j] for h in range(2)) for i,j in product(range(2),repeat=2))
    paid=[MM(plus(scale(s,inputs[j,l,0]) for j,l,s in L),
             plus(scale(s,inputs[j,l,1]) for j,l,s in R)) for L,R in zip(GL,GR)]
    unique=set().union(*(set(b) for b in B))
    bankdata={(j,a,h,b):MM(inputs[j,a,0],inputs[h,b,1]) for j,a,h,b in unique}
    for i in D:
        correct=plus([paid[g] for g in D[i]]+[scale(c,bankdata[e]) for e,c in B[i].items()])
        assert correct==plus(MM(inputs[i,l,0],inputs[i,l,1]) for l in range(w))
    surplus=len(GL)-k
    assert surplus==n+1
    return dict(width=w,ambient_points=n,targets=k,paid_private_shared=len(GL),
        crossed_bank_keys=len(unique),bank_route_uses=sum(map(len,B)),ordered_coefficients=counted,
        matrix_outputs=k,max_abs_bank_weight=max(abs(c) for bb in B for c in bb.values()))

out=[]
for n in (3,4,5,7,9):
    ss=list(range(n)); allE=list(combinations(ss,2)); groups=[allE]
    if n>=4:groups.append(allE[:-1])
    if n>=5:groups.append(sorted(gen.sample(allE,2*n-1)))
    for E in groups:out.append(assemble(ss,E,lambda j,v:v not in E[j]))
# Complete Steiner triples in F3².
def a3(a,b):
    return tuple((x+y)%3 for x,y in zip(a,b))
def n3(a):
    return tuple((-x)%3 for x in a)
def s3(a,b):
    return a3(a,n3(b))
F=list(product(range(3),repeat=2))
lines=sorted({tuple(sorted((u,v,n3(a3(u,v))))) for u,v in combinations(F,2)})
assert len(lines)==12
active={}
for j,L in enumerate(lines):
    z=L[0]
    dir=tuple(s3(v,z) for v in L)
    cos=lambda a:tuple(sorted(a3(a,v) for v in dir))
    zero=cos((0,0))
    def act(a):
        u=s3(a,z)
        C=cos(u)
        return C!=zero and C<cos(n3(u))
    active[j]=tuple(a for a in F if act(a))
out.append(assemble(F,lines,lambda j,v:v in active[j]))
result={'fixtures':out,'ordered_coefficients':sum(z['ordered_coefficients'] for z in out),
        'integer_matrix_outputs':sum(z['matrix_outputs'] for z in out)}
Path(__file__).with_name('MULTILANE-PRIVATE-WIDTH4-SHARP-TAPE-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

