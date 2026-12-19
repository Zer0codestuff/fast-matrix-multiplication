"""Exact lift of modular orbit supports and direct coefficient audit after expansion."""
from collections import defaultdict,Counter
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
from math import prod
import json,gzip,sys
from merge_weighted_pairs_exact import load,read,normalize,norm
p=Path(__file__).resolve().parent

def run(n,path,scout,ids,cut,mode):
    start=perf_counter();d=n//2;fixed=tuple(sorted(set((0,1,2,3,d-1,d,*cut))));deleted={d+q for q in cut};ordinary=[i for i in range(d) if i not in fixed];labels={h:i for i,h in enumerate((*fixed,*ordinary))};o=len(fixed);T=[];tags=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'))
    with gzip.open(path,'rt') as f:
        S,rr=load(f);S=list(map(int,S));T=[read(L) for L in f]
    K=[(h,tuple(labels[i] for i in v),s) for h,v,s in tags];assert len(K)==rr;active=[list(range(a)) if a!=2*d-len(cut) else [i for i in range(2*d) if i not in deleted] for a in S];rev=[{i:j for j,i in enumerate(a)} for a in active]
    A0=json.load(open(scout));cols={};relations=[]
    for q in A0:
        if q['removed_leg']!=mode:continue
        tp=q['marks'];mark=o+tp;B=defaultdict(list);m=len(ordinary)-tp
        def canon(seq):
            v={};return tuple(i if i<mark else v.setdefault(i,mark+len(v)) for i in seq)
        def tags0(g):
            k,v,c=g;w=min(canon(v[i:]+v[:i]) for i in range(3)) if k=='cube' else canon(v);return k,w,c
        for i,k in enumerate(K):B[tags0(k)].append(i)
        legs=((mode+1)%3,(mode+2)%3);side=S[legs[1]]*S[(legs[1]+1)%3]
        @memo(None)
        def coord(j,u):
            i,k=divmod(u,S[(j+1)%3]);i=active[j][i];k=active[(j+1)%3][k];a,b=divmod(i,d);c,e=divmod(k,d);return (a if a<2 else 0),(c if c<2 else 0),(labels[b] if a<2 else labels[d]),(labels[e] if c<2 else labels[d])
        @memo(450000)
        def row(u,v):
            j,k,i,l=coord(legs[0],u);s,t,c,e=coord(legs[1],v);Q=canon((i,l,c,e));return sum((2*y+w)*(128**i) for i,(w,y) in enumerate(zip((j,k,s,t),Q)))
        @memo(600)
        def col(key):
            I=B[key];V=T[I[0]][1];R=defaultdict(int)
            for (i,u),(j,v) in product(V[legs[0]],V[legs[1]]):R[row(i,j)]+=u*v*len(I)
            return {i:v for i,v in R.items() if v}
        def add_row(R,E):
            p0=dict(E)
            while p0:
                i=min(p0);a=p0[i];h=R.get(i)
                if h is None:R[i]={j:b/a for j,b in p0.items()};return
                for j,b in h.items():
                    c=p0.get(j,F(0))-a*b
                    if c:p0[j]=c
                    else:p0.pop(j,None)
        @memo(200000)
        def orientation(src,dst,key):
            ka,va,sa=K[src];kb,vb,sb=K[dst]
            for rot in range(3 if ka=='cube' else 1):
                W=vb[rot:]+vb[:rot];F0=dict(zip(va,W));
                if any((u<mark or v<mark) and u!=v for u,v in F0.items()):continue
                if any(F0.get(u)!=v for u,v in zip(va,W)) or len(set(F0.values()))!=len(F0):continue
                co={};left=sorted(set(F0.values()));unusedA=[i for i in range(mark,d+1) if i not in F0];unusedB=[i for i in range(mark,d+1) if i not in left];F0.update(zip(unusedA,unusedB,strict=True));A1=T[src][1];B1=T[dst][1];sg=1
                for j in legs:
                    U={};
                    for i,c in A1[j]:
                        u0,v0,uu,vv=coord(j,i);u1,v1=F0.get(uu,uu),F0.get(vv,vv)
                        qw,rw=(fixed+tuple(ordinary))[u1],(fixed+tuple(ordinary))[v1];dr=(qw+u0*d if qw!=d else 2*d);dc=(rw+v0*d if rw!=d else 2*d)
                        dr=rev[j][dr];dc=rev[(j+1)%3][dc];U[dr*S[(j+1)%3]+dc]=c
                    V=dict(B1[j]);
                    if U==V:continue
                    if all(U.get(i)==-x for i,x in V.items()) and len(U)==len(V):sg=-sg;continue
                    break
                else:return sg
            raise ValueError(('invalid projective transport',tags[src],tags[dst],key))
        for si,U in enumerate(q['relations']):
            if si not in ids:continue
            keys=[(k,tuple(v),r) for (k,v,r),w in U];R={};rows=defaultdict(dict)
            for k,T0 in enumerate(keys):
                for i,w in col(T0).items():rows[i][k]=F(w)
            for v in sorted(rows.values(),key=len):
                add_row(R,v)
                if len(R)==len(keys):break
            free=sorted(set(range(len(keys)))-set(R));print('support',si,len(keys),'rows',len(rows),'nullity',len(free),'elapsed',round(perf_counter()-start,1),flush=True)
            for j in free:
                A={j:F(1)}
                for i,R0 in sorted(R.items(),reverse=True):
                    v=-sum(a*A.get(k,F(0)) for k,a in R0.items() if k!=i)
                    if v:A[i]=v
                assert all(not sum(v0*A.get(i,F(0)) for i,v0 in m0.items()) for m0 in rows.values());C={it:A[i]*orientation(B[k][0],it,k) for i,k in enumerate(keys) if i in A for it in B[k]};N=defaultdict(int);D0=__import__('math').lcm(*(c.denominator for c in C.values()))
                for i,d0 in C.items():
                    c=int(d0*D0)
                    W=T[i][1]
                    for (g,w),(h,v) in product(W[legs[0]],W[legs[1]]):N[g*side+h]+=c*w*v
                Z=sum(bool(v) for v in N.values());print('exact dense pair',si,'pivot',keys[j],'expanded',len(C),'rows',len(N),'mismatch',Z,flush=True)
                if Z:continue
                relations.append(dict(modular_support=si,representative_pivot=keys[j],source_pivot=B[keys[j]][0],source_tag=tags[B[keys[j]][0]],orbit_relation=[[keys[i],str(v)] for i,v in A.items()],expanded=[[i,str(v)] for i,v in C.items()],canonical_rows=len(rows),full_pair_rows=len(N),violations=0))
            (p/(Path(path).name.removesuffix('.txt.gz')+'-E39-exact-pair-lifts-B.json')).write_text(json.dumps(relations,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),set(map(int,sys.argv[4].split(','))),tuple(map(int,sys.argv[5].split(','))),int(sys.argv[6]))
