#!/usr/bin/env python3
"""Exact checks of guard projectivity/erasures and full-output retractions."""
from itertools import combinations,product
import json
from verify_robust_core import expand,lin,rank


def field_mul(a,b,p,f):
    d=len(f)
    out=[0]*d
    for t in b:
        for j,k in enumerate(a):out[j]=(out[j]+t*k)%p
        k=a[-1]
        a=tuple(((0 if j==0 else a[j-1])-k*f[j])%p for j in range(d))
    return tuple(out)


def extension_fixture(p,f,m,b):
    d=len(f)
    elements=list(product(range(p),repeat=d))
    z=(0,)*d
    k1=(1,)+(0,)*(d-1)
    nonzero=elements[1:]
    assert all(any(field_mul(x,y,p,f)==k1 for y in nonzero) for x in nonzero)
    diag=[]
    for u in elements:
        for i in range(d):
            x=tuple(int(i==j) for j in range(d))
            v=[]
            for j in range(m):
                v.extend(x)
                x=field_mul(x,u,p,f)
            diag.append(tuple(v))
    n=d*m
    symbolic=[]
    for v in diag:
        i=next(k for k,x in enumerate(v) if x)
        for j in range(n):
            if j==i:continue
            coeff={}
            for k,x in enumerate(v):
                if x:
                    coeff[j*n+k]=v[i]*x%p
                    if v[j]:coeff[i*n+k]=-v[j]*x%p
            assert coeff
            symbolic.append(coeff)
    cases=0
    for omit in combinations(range(len(diag)),b):
        omit=set(omit)
        br=[{i:x for i,x in enumerate(v) if x}
            for j,v in enumerate(diag) if j not in omit]
        assert rank(br,p)==n
        ar=[x for j,x in enumerate(symbolic) if j//(n-1) not in omit]
        assert rank(ar,p)==n*n-1
        cases+=1
    return dict(kind='projective_marked_code',p=p,Q=p**d,m=m,loss=b,
                erasure_cases=cases,survivor_span=n,endomorphism_dimension=1)


def coordinate_fixture(p,n):
    # A's entire physical output is kept. B inputs use J×G data and
    # independent spare physical row 1; C uses G×{0} only.
    J=(0,2); G=(1,3); B=(1*n+0,1*n+2)
    K={(0,0,0):1,(0,1,1):2,(1,0,1):1,(1,1,0):3}
    K={k:v%p for k,v in K.items() if v%p}
    bsec=lambda i:{B[i]:1}
    csec=lambda i:{G[i]*n:1}
    def BP(j,k):
        if j in J and k in G:
            return {b:K[J.index(j),b,G.index(k)] for b in range(2)
                    if (J.index(j),b,G.index(k)) in K}
        if j*n+k in B:return {B.index(j*n+k):1}
        return {}
    def CP(k,i):
        return {G.index(k):1} if k in G and i==0 else {}
    def embed(x,sec):
        y={}
        for k,t in x.items(): y=lin(y,sec(k),t,p)
        return y
    source=[];residue=[];projected=[]
    for i,j,k in product(range(n),repeat=3):
        a,b,c={i*n+j:1},{j*n+k:1},{k*n+i:1}
        source.append((a,b,c))
        pb,pc=BP(j,k),CP(k,i)
        B0,C0=embed(pb,bsec),embed(pc,csec)
        b1,c1=lin(b,B0,-1,p),lin(c,C0,-1,p)
        if b1:residue.append((a,b1,c))
        if B0 and c1:residue.append((a,B0,c1))
        if pb and pc:projected.append((a,pb,pc))
    payload=[({J[a]:v},bsec(b),csec(c)) for (a,b,c),v in K.items()]
    assert expand(residue+payload,p)==expand(source,p)
    assert expand(projected,p)=={(J[i],j,k):v for (i,j,k),v in K.items()}
    for A,b,c in residue:
        bp={};cp={}
        for j,x in b.items():bp=lin(bp,BP(*divmod(j,n)),x,p)
        for k,x in c.items():cp=lin(cp,CP(*divmod(k,n)),x,p)
        assert not bp or not cp
    return dict(kind='ordinary_full_first_section',n=n,p=p,positions=n**6,anchors=len(residue),
                full_first_projection_positions=n*n*4,payload_nonzeros=len(payload))


def pivot_fixture():
    # K is an anchored 1×1 plus the one free lower-left position.
    # A separate scalar is appended in three disjoint exterior axes.
    # One excess slot splits the first factor through a second outside direction.
    p=2
    raw=[({0:1,3:1},{0:1},{0:1}),({1:1},{0:1},{1:1}),
         ({3:1},{0:1},{0:1}),({2:1},{1:1},{2:1})]
    E=expand(raw,p)
    assert E=={(0,0,0):1,(1,0,1):1,(2,1,2):1}
    after=raw.copy()
    after[0]=({0:1,1:1,3:1},{0:1},{0:1})
    after[1]=({1:1},{0:1},{0:1,1:1})
    assert expand(after,p)==E
    observed=set()
    for y in (raw,after):
        for pivot in (2,3):
            PA={0:{0:1},1:{1:1},pivot:{},5-pivot:{1:1}}
            current=[]
            for a,b,c in y:
                a0={}
                for k,t in a.items():a0=lin(a0,PA[k],t,p)
                if a0 and b.get(0) and (c.get(0) or c.get(1)):current.append((a0,b,c))
            assert len(current)<=3 and expand(current,p)=={(0,0,0):1,(1,0,1):1}
            # The anchor span has one possible basis. Raw labels with
            # nonzero compressed anchor give its lift; the mask quotients out.
            a,=[a for a,b,c in current if a.get(0)]
            observed.add(a.get(1,0))
    assert observed=={0,1}
    return dict(kind='moving_first_pivot',fields=2,exact_local_changes=1,retractions=4,
                different_mask_completions=2,protected_scalar=1,slack=1)


if __name__=='__main__':
    for v in (extension_fixture(2,(1,1,0),2,1),
              extension_fixture(3,(1,0),2,1),
              extension_fixture(5,(2,0),2,2),
              coordinate_fixture(2,4),coordinate_fixture(3,4),pivot_fixture()):
        print(json.dumps(v,sort_keys=True,separators=(',',':')))
