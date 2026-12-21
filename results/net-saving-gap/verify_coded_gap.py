#!/usr/bin/env python3
"""Exact code, sparse witness, and observer matrix-factorization fixtures."""
from itertools import combinations,product
import json
from pathlib import Path
import sys
for parent in Path(__file__).resolve().parents:
    for name in ('bounded-peak-flip-graph','bounded-slack-review'):
        sibling=parent/name
        if (sibling/'verify_robust_core.py').is_file():
            sys.path.insert(0,str(sibling))
from verify_robust_core import expand,lin,rank


def fld_mul(a,b,p,poly):
    out=[0]*len(poly)
    for b0 in b:
        out=[(z+b0*w)%p for z,w in zip(out,a)]
        top=a[-1]
        a=tuple(((0 if j==0 else a[j-1])-top*poly[j])%p for j in range(len(poly)))
    return tuple(out)


def dot(a,b,p):
    return sum(i*j for i,j in zip(a,b))%p


def code_fixture(p,poly,g):
    d=len(poly)
    F=list(product(range(p),repeat=d))
    nz=F[1:]
    k=(g+d-1)//d
    nodes=F[:2*k]
    assert len(nodes)==2*k
    one=(1,)+(0,)*(d-1)
    assert all(any(fld_mul(x,y,p,poly)==one for y in nz) for x in nz)
    history=[]
    weights=[0]*len(nz)
    for t in range(16*d*(p-1).bit_length()):
        before=sum(1<<(t-v) for v in weights)
        scores=[sum((1<<(t-w))*(2 if not dot(a,b,p) else 1)
                    for a,w in zip(nz,weights)) for b in F]
        j=min(range(len(F)),key=scores.__getitem__)
        assert p*scores[j]<=(p+1)*before
        history.append(F[j])
        weights=[w+bool(dot(a,F[j],p)) for a,w in zip(nz,weights)]
    r=len(history)
    assert min(weights)>r//8
    mindist=2*k*r
    for v in product(range(p),repeat=g):
        if not any(v):continue
        buf=v+(0,)*(k*d-g)
        word=[buf[j*d:j*d+d] for j in range(k)]
        vals=[]
        for u in nodes:
            x=(0,)*d
            for c in reversed(word):
                y=fld_mul(x,u,p,poly)
                x=tuple((a+b)%p for a,b in zip(y,c))
            vals.append(x)
        assert sum(bool(any(a)) for a in vals)>=k+1
        wt=sum(bool(dot(x,y,p)) for x,y in product(vals,history))
        mindist=min(mindist,wt)
    assert 16*mindist>=2*k*r
    print(json.dumps(dict(test='concatenated_observer',p=p,g=g,nodes=len(nodes),inner_len=r,
                          inner_distance=min(weights),messages=p**g-1,coded_length=2*k*r,distance=mindist),
                     sort_keys=True,separators=(',',':')))


def neighbors(m,v):
    x,y=divmod(v,m)
    return {(a%m)*m+b%m for a,b in ((x,y),(x+2*y,y),(x-2*y,y),
                (x+2*y+1,y),(x-2*y-1,y),(x,y+2*x),(x,y-2*x),
                (x,y+2*x+1),(x,y-2*x-1))}


def witness_fixture(m=3):
    n=m*m
    R=[neighbors(m,v) for v in range(n)]
    assert all(j in R[i] for j in range(n) for i in R[j])
    tests=[set(s) for s in combinations(range(n),3)]
    power=1
    while min(len(set.union(*(R[x] for x in a))) for a in tests)<n-1:
        R=[set.union(*(R[y] for y in S)) for S in R]
        power+=1
        assert power<=10
    tuples=[(x,y,z) for y in range(n) for x in sorted(R[y]) for z in sorted(R[y])]
    tested=0
    for A,B,C in product(tests,repeat=3):
        hit=set.union(*(R[x] for x in A))&B&set.union(*(R[x] for x in C))
        assert hit
        tested+=1
    occ=[max(sum(row[i]==j for row in tuples) for j in range(n)) for i in range(3)]
    print(json.dumps(dict(test='sparse_path_witness_cover',label_grid=m,label_count=n,walk_power=power,
                          sparse_tuples=len(tuples),full_cube=n**3,matching_subsets_tested=tested,max_incidence=occ),
                     sort_keys=True,separators=(',',':')))


def coords(base,v,p):
    rows={}
    for k,x in enumerate(base):
        a=x.copy(); expr={k:1}
        while a:
            i=min(a)
            if i not in rows:
                u=pow(a[i],-1,p)
                rows[i]=({j:t*u%p for j,t in a.items()},
                         {j:t*u%p for j,t in expr.items()})
                break
            w=a[i]; r,e=rows[i]
            a=lin(a,r,-w,p);expr=lin(expr,e,-w,p)
        assert a
    v=v.copy();c={}
    while v:
        i=min(v)
        if i not in rows:return None
        w=v[i]; r,e=rows[i]
        v=lin(v,r,-w,p);c=lin(c,e,w,p)
    return c


def scale(a,c,p):
    return {i:x*c%p for i,x in a.items() if x*c%p}


def shear(T,i,j,k,t,x,p):
    a,b=list(T[i]),list(T[j])
    assert a[k]==b[k]
    z=3-k-t
    old=expand((a,b),p)
    a[t]=lin(a[t],b[t],x,p);b[z]=lin(b[z],a[z],-x,p)
    assert expand((a,b),p)==old
    T[i],T[j]=tuple(a),tuple(b)
    return 1


def observer_fixture(p):
    e0={0:1};root={0:1};tag={1:1};a={0:1}
    H=({1:1},{2:1},{1:1,2:1},{1:1,2:-1%p})
    d=({2:1},{3:1},{4:1},{5:1})
    exact=0;merges=0;rotations=0
    for v in range(1,16):
        wrong={j for j in range(4) if v>>j&1}
        obs=[]
        for k in (1,2):
            row={j+2:H[j][k] for j in wrong if k in H[j]}
            if row:obs.append(({k:1},row,e0))
        if len(obs)==2 and rank([z[1] for z in obs],p)==1:
            c,=coords([obs[0][1]],obs[1][1],p).values()
            obs=[(lin(obs[0][0],obs[1][0],c,p),obs[0][1],e0)]
        assert len(obs)==rank([H[j] for j in wrong],p)
        for j in sorted(wrong):
            h=H[j];delta=1
            cov=coords([v[0] for v in obs],h,p)
            assert cov
            i=min(cov)
            for k,z in cov.items():
                if k==i:
                    P,D,C=obs[i];obs[i]=(scale(P,z,p),scale(D,pow(z,-1,p),p),C)
                else:
                    rotations+=shear(obs,i,k,2,0,z,p)
            assert obs[i][0]==h
            tape=obs+[(lin(a,h,1,p),root,e0),(a,d[j],tag)]
            u,vv=len(tape)-2,len(tape)-1
            old=expand(tape,p)
            exact+=shear(tape,u,i,2,0,-1,p)
            exact+=shear(tape,u,vv,0,1,delta,p)
            exact+=shear(tape,u,i,2,0,1,p)
            assert expand(tape,p)==old
            obs=tape[:-2]
            if not obs[i][1]:
                merges+=1; del obs[i]
            elif rank([v[1] for v in obs],p)<len(obs):
                ids=[z for z in range(len(obs)) if z!=i]
                cov=coords([obs[z][1] for z in ids],obs[i][1],p)
                assert cov
                for k,z in cov.items():exact+=shear(obs,i,ids[k],2,1,-z,p)
                assert not obs[i][1]
                merges+=1;del obs[i]
            remain={z for z in wrong if z>j}
            ref=[(H[z],d[z],e0) for z in sorted(remain)]
            assert expand(obs,p)==expand(ref,p)
            assert len(obs)==rank([H[z] for z in remain],p)
        assert not obs
    print(json.dumps(dict(test='ordinary_coded_observer_local_steps',p=p,start_defect_sets=15,
                          exact_shears=exact,basis_changes=rotations,merges=merges),
                     sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    code_fixture(2,(1,1,0,0),8)
    code_fixture(3,(1,0),4)
    witness_fixture()
    for p in (2,3,5):observer_fixture(p)
