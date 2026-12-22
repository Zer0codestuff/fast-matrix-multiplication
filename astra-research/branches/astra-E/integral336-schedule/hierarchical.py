#!/usr/bin/env python3
"""Block-faithful addition/subtraction schedules for the already verified integral tapes."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import hashlib,json,math,sys
from linear import best_linear,transpose_rows,multiply_tapes,validate,cse
from flat_baseline import D,read,check_whole
from verify_published_mm8 import base

def matmul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return [list(col) for col in zip(*A)]
def inv2(r):
    a,b,c,d=r;assert abs(a*d-b*c)==1
    k=a*d-b*c;return [[d*k,-b*k],[-c*k,a*k]]
def unit(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def invert(A):
    n=len(A)
    v=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next((k for k in range(j,n) if v[k][j]),None)
        if k is None:return
        v[j],v[k]=v[k],v[j]
        p=v[j][j];v[j]=[x/p for x in v[j]]
        for k,r in enumerate(v):
            if k!=j and r[j]:
                p=r[j];v[k]=[x-p*y for x,y in zip(r,v[j])]
    z=[r[n:] for r in v]
    if any(v.denominator!=1 for r in z for v in r):return
    return [[int(v) for v in r] for r in z]
def sparse(A):return [{j:c for j,c in enumerate(row) if c} for row in A]
def data(s):
    if s==1041:
        f=D/'verify-D1040-DPS48-all-ring-336-block-tape.json';G=None
    else:
        f=D/'verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json'
        G=json.loads((D/'verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json').read_text())['slots'] if s==1047 else None
    m=json.loads(f.read_text())['all_primitive_outer_map_contents']
    assert all(str(t['content'])=='1' for t in m)
    q=base('strassen')[0]
    prepared=[[] for _ in range(3)];decoders=[[] for _ in range(3)]
    for h,t in enumerate(m):
        for a in range(3):
            y=[[0]*64 for _ in range(4)]
            for b,coef in enumerate(t['integer_primitive_outer_maps'][a]):
                i,j=divmod(b,4)
                for c in range(4):
                    p,r=divmod(c,2);ix=(2*i+p)*8+2*j+r
                    for u in range(4):y[u][ix]=coef[u][c] if a<2 else coef[c][u]
            g=G[h]['gauges'] if G is not None else [(1,0,0,1)]*3
            lhs=[list(g[a][:2]),list(g[a][2:])];rhs=inv2(g[(a+1)%3])
            leg=[]
            for row in q:
                R=[[row[a].get(2*i+j,0) for j in range(2)] for i in range(2)]
                if a==2:R=tr(R)
                z=matmul(matmul(lhs,R),rhs)
                if a==2:z=tr(z)
                leg.append(z[0]+z[1])
            prepared[a].append(y);decoders[a].append(leg)
    return prepared,decoders,hashlib.sha256(f.read_bytes()).hexdigest()

def local_variants(B,L):
    ans=[]
    ch=[unit(4)]
    for r in combinations(L,4):
        ch.append(list(r))
    seen=set()
    for b in ch:
        if tuple(map(tuple,b)) in seen:continue
        seen.add(tuple(map(tuple,b)))
        iv=invert(b)
        if iv is None:continue
        X=matmul(b,B);Y=matmul(L,iv)
        assert matmul(Y,X)==matmul(L,B)
        ans.append((X,Y))
    return ans
def cost(v):
    return sum((1 if x else 0)+((abs(x)-1).bit_length() if abs(x)>1 else 0)for x in v)-1
def rnorm(row):
    d=next((c for c in row if c),0)
    return tuple((-x if d<0 else x)for x in row)
def choices(pre,dec,kind):
    c=[local_variants(*x) for x in zip(pre,dec)]
    gen=tuple(tuple(r) for C in c for a,_ in C for r in a)
    if kind=='basic':return [x[0] for x in c]
    if kind=='min-local':return [min(x,key=lambda t:sum(map(cost,t[0]+t[1]))) for x in c]
    if kind in ('shared-1','shared-2'):
        hist={}
        for opts in c:
            for z in {rnorm(v) for a,b in opts for v in a}:
                hist[z]=hist.get(z,0)+1
        weight={'shared-1':0.65,'shared-2':1.0}[kind]
        return [min(x,key=lambda t:sum(cost(r)/(hist[rnorm(r)]**weight) for r in t[0])+sum(map(cost,t[1]))) for x in c]
    raise ValueError(kind)

def hierarchical_leg(choice,leg,outside='both'):
    pre=[r for B,_ in choice for r in sparse(B)]
    dec=[]
    for j,(_,L) in enumerate(choice):
        for a in sparse(L):dec.append({4*j+i:v for i,v in a.items()})
    assert len(pre)==192 and len(dec)==336
    primary,info=best_linear(pre,64,search=[(1,2,1),(2,2,1),(2,4,1),(2,4,2)])
    # Decoding supports of separate leaves never share raw prepared inputs; global CSE remains exact.
    local,_=best_linear(dec,192,search=[(1,2,1),(2,2,2)])
    forward=multiply_tapes(primary,local)
    if leg==2:
        # Transpose only after composition to expose shared accumulators.
        from linear import reverse
        forward=reverse(forward)
    return forward,dict(primary=len(primary['gates']),local=len(local['gates']),outer_settings=info)

def main():
    for s in map(int,sys.argv[1:] or [1047,1041]):
        src,sha=read(s);pre,dec,outersha=data(s)
        legs=list(map(list,zip(*src)))
        for a in range(3):
            expected=[y for B,L in zip(pre[a],dec[a]) for y in sparse(matmul(L,B))]
            assert legs[a]==expected,(s,a)
        p=[];st=[]
        for a in range(3):
            opts=[]
            for k in ('basic','min-local','shared-1','shared-2'):
                T,I=hierarchical_leg(choices(pre[a],dec[a],k),a)
                validate(T,transpose_rows(legs[a],64) if a==2 else legs[a])
                print(s,a,k,len(T['gates']),I,flush=True)
                opts.append((T,dict(variant=k,**I)))
            T,I=min(opts,key=lambda z:len(z[0]['gates']));p.append(T);st.append(I)
        check_whole(src,sha,*p,dict(method='48 literal outer maps + 7 products per leaf',perleg=st,outersha=outersha),Path(__file__).with_name(f'block-{s}-certified.json'))
if __name__=='__main__':main()
