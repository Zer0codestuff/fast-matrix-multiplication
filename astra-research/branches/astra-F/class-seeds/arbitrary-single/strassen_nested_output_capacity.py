#!/usr/bin/env python3
"""Exact low-dimensional native output capacity of arbitrary nested Strassen gauges."""
from strassen_nested_seed49 import *

def check(m):
 c=[bitcode(t[m]) for t in F0];S=[len(system_cols(c[j] for j in bits(u))) for u in range(128)]
 f=[max((u.bit_count() for u in range(128) if S[u]<=k),default=0) for k in range(5)]
 assert f==[0,1,3,5,7]
 # A common flag in an unchanged inner Strassen scheme realizes each profile bound.
 u=0;C=[]
 for k in range(1,5):
     n=next(v for v in range(1,128) if v&u==u and S[v]==k and v.bit_count()==f[k]);C.append(n);u=n
 A=[0]*17;W=[None]*17;shape=defaultdict(set)
 for Z in product(range(5),repeat=7):
    V=[sum(1<<j for j,z in enumerate(Z) if z>=k) for k in range(1,5)]
    d=sum(S[v] for v in V)
    n=sum(f[z] for z in Z)
    if n>A[d]:A[d]=n;W[d]=Z
    if d<=4 and n>=7:
     shape[d,n].add((tuple(sorted(Z,reverse=True)),tuple(S[u] for u in V)))
 for j in range(1,17):
    if A[j]<A[j-1]:A[j]=A[j-1];W[j]=W[j-1]
 B={q:next(k for k in range(q,50) if A[k-q]>=k+1) if any(A[k-q]>=k+1 for k in range(q,min(q+16,49)+1)) else None for q in range(1,13)}
 print(m,'capacity',A,'quotient min external',B,'small shapes',dict(shape),flush=True)
 a,b=(m+1)%3,(m+2)%3;P=[(bitcode(t[a]),bitcode(t[b])) for t in F0];selectors=[[] for _ in range(7)]
 for x,y in product(range(1,16),repeat=2):
    z=sum((((x&u).bit_count()*(y&v).bit_count())&1)<<j for j,(u,v) in enumerate(P))
    if z.bit_count()==1:selectors[z.bit_length()-1].append((x,y))
 assert list(map(len,selectors))==[2,9,9,9,9,9,9]
 return {'mode':m,'decomposable_outer_selectors':selectors,'third_columns':c,'inner_capacity':f,'flag':C,'capacity':A,'witness_depths':W,'quotient_min_external':B,
         'dimension4_seven_or_more':[(k,sorted(v)) for k,v in sorted(shape.items())]}
if __name__=='__main__':
 X=[check(m) for m in range(3)];assert X[0]['capacity']==X[1]['capacity']==X[2]['capacity']
 (H/'strassen_nested_output_capacity.json').write_text(json.dumps(X,separators=(',',':'))+chr(10))
