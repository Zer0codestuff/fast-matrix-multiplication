#!/usr/bin/env python3
"""Track every rational pivot prime of the exact small-weight proof; outside these primes the identical proof specializes."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from itertools import product
import json,math
import verify_C1200_trace_mask_border9_standalone as C
from verify_C1201_trace_mask_weight_block_acceleration import recheck
from scout_C1203_trace_mask_sparse_weight_engine import pairgroups

@lru_cache(maxsize=None)
def factors(n):
 n=abs(n);out=[]
 for p in (2,3):
    if n%p==0:out.append(p)
    while n%p==0:n//=p
 p=5
 while p*p<=n:
    if n%p==0:out.append(p)
    while n%p==0:n//=p
    p+=2
 if n>1:out.append(n)
 return tuple(out)

class Trace(C.Field):
 def __init__(self):super().__init__(0);self.pr=set();self.maxint=0;self.elims=0
 def inv(self,v):
    v=Q(v);self.pr.update(factors(v.numerator));self.pr.update(factors(v.denominator));self.maxint=max(self.maxint,abs(v.numerator),v.denominator);self.elims+=1
    return 1/v


def dual(M,E,side):
 P,W,G=pairgroups(M,side);D={k:{} for k in G};R={k:[] for k in G};I=[];rref=M.F.red
 for x in E:
    bb=defaultdict(list)
    for v in x['basis']:
        inds=[i for i,u in enumerate(v) if u];w=W[inds[0]];assert all(W[i]==w for i in inds)
        bb[w].append([v[i] for i in G[w]])
    z={}
    for w,g in G.items():
        u=tuple(map(tuple,rref(bb.get(w,[]))[0]));L=D[w]
        if u not in L:
            L[u]=len(L);Q=M.F.null(list(u),len(g));R[w].append(Q)
        z[w]=L[u]
    I.append(z)
 return dict(coords=P,weights=W,blocks=G,ann=R,index=I,side=side)

def prep(M,cols,I,R):
 i,j=R['side']; k=3-i-j; lookup={v:x for x,v in enumerate(M.triples)};ans=[];pats=[]
 for w,S in I.items():
    rel=[];Z=[]
    for c,u in enumerate(M.W[k]):
        z=tuple(a-b for a,b in zip(w,u));
        if z not in R['blocks']:continue
        rr=[]
        for r in R['blocks'][z]:
            v=[0]*3;v[i],v[j]=R['coords'][r];v[k]=c;rr.append(lookup[tuple(v)])
        G=[[cols[h][row] for h in S] for row in rr];
        if not any(x!=0 for row in G for x in row):continue
        rel.append(z); Z.append([[ [sum(a*b for a,b in zip(v,col)) for col in zip(*G)] for v in A] for A in R['ann'][z]])
    ids=[];B=[];seen={};canonical={}
    for E in R['index']:
        key=tuple(E[z] for z in rel)
        if key not in seen:
            X=[x for a,k in zip(Z,key) for x in a[k]];R0=tuple(map(tuple,M.F.red(X)[0]));
            if R0 not in canonical:canonical[R0]=len(canonical);B.append(R0)
            seen[key]=canonical[R0]
        ids.append(seen[key])
    ans.append(ids);pats.append(B)
 return list(zip(*ans)),pats

if __name__=='__main__':
 F=Trace();M=C.Model(F);LL=[M.envelopes(*s)[0] for s in C.PAIRS];R1,R2=[dual(M,z,s) for z,s in zip(LL[1:],C.PAIRS[1:])];out=[];ref=[]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);I={}
    for j,u in enumerate(B):
        ww={M.weight(x) for x,z in zip(M.triples,u) if z};assert len(ww)==1;I.setdefault(ww.pop(),[]).append(j)
    n=list(map(len,I.values()));a,AX=prep(M,B,I,R1);b,BX=prep(M,B,I,R2)
    tab=[[[n[l]-len(F.red(P+Q)[1]) for Q in BX[l]] for P in AX[l]] for l in range(len(n))]
    mx=0
    for j,k in product(range(len(a)),range(len(b))):
        d=sum(tab[l][a[j][l]][b[k][l]] for l in range(len(n)));mx=max(mx,d)
        if d<8:continue
        z=recheck(M,F,LL,i,j,k);o=dict(i=i,j=j,k=k,**z);(ref if z['exact_refinement'] else out).append(o)
    print(i,'max',mx,'pivots',F.elims,'prime exceptions',sorted(F.pr),'maxnum',F.maxint,flush=True)
 assert not out
 Z=dict(exceptional_primes=sorted(F.pr),nonzero_rational_pivots=F.elims,max_pivot_integer=F.maxint,residual=out,exact_refinements=ref)
 Path('C-FMM-1205-WIDTH3-TRACE-MASK-BAD-PRIMES-EXACT.json').write_text(json.dumps(Z,indent=2)+'\n')
