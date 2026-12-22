#!/usr/bin/env python3
"""Independent exact check of the sparse margin chart and signed counterterms."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from fractions import Fraction
from collections import Counter
import json
p=Path('../astra-E/integral-pan-margin/ONE-SIDED-MARGIN.md')
assert sha256(p.read_bytes()).hexdigest().startswith('8adf672c')
def sym(n):return [(r,n,n,1)for r in range(3)]
def mixed(n):
 m=1-n
 return [
 [(0,n,n,-1),(1,m,n,+1),(2,n,m,+1)],
 [(1,n,m,+1),(2,n,n,+1),(0,m,n,+1)],
 [(2,m,n,-1),(0,n,m,+1),(1,n,n,+1)]]
survivors=Counter()
discard=Counter()
for n in (0,1):
 for source,coeff in [(list(product(*([sym(n)]*3))),Fraction(1,3)),(list(product(*mixed(n))),Fraction(1))]:
    for R in source:
       arc=[t[0]for t in R]
       if len(set(arc))!=2:continue
       i=next(i for i in range(3)if arc.count(arc[i])==1)
       q=arc[(i+1)%3]
       w=coeff*R[0][-1]*R[1][-1]*R[2][-1]
       if arc[i]!=(q+1)%3:
          discard[(n,i)]+=1
          continue
       k=(i,tuple((a,b)for _,a,b,_ in R))
       survivors[k]+=w
S={k:v for k,v in survivors.items()if v}
assert len(S)==24 and all(abs(v)==1 for v in S.values())
E=Counter()
for i,f,g,x in product(range(3),range(2),range(2),range(2)):
 if i==0:labs=[(f,g),(f,g),(x,f)];s=-1
 if i==1:labs=[(x,f),(f,g),(f,g)];s=(-1)**(f+g+1)
 if i==2:labs=[(f,g),(x,f),(f,g)];s=(-1)**(f+x+1)
 E[(i,tuple(labs))]+=s
assert {k:v for k,v in E.items()if v}=={k:-v for k,v in S.items()}
def chart(h,ext):
 W=[1]*(h+1)+[-1]*(h+1)
 p0,m0=0,h+1;I=list(range(1,h+1));J=[h+1+i for i in I]
 d=len(W);X=[];Y=[]
 def vec(inds):
    q=[0]*d
    for i,w in inds:q[i]=w
    return q
 for a,b in zip(I,J):X.append(vec([(a,1),(b,1)]))
 for a in I:X.append(vec([(a,1),(m0,1)]))
 for b in J:Y.append(vec([(b,-1)]+([]if ext else [(p0,-1)])))
 for a,b in zip(I,J):Y.append(vec([(a,1),(b,1)]))
 if ext:X.append(vec([(p0,1),(m0,1)]));Y.append(vec([(p0,1)]))
 assert all(sum(x*w for x,w in zip(r,W))==0 for r in X)
 assert [sum(x*w for x,w in zip(r,W))for r in Y]==([1]*h+[0]*h+[1]if ext else [0]*(2*h))
 assert all(sum(i*j*w for i,j,w in zip(x,y,W))==(a==b)for a,x in enumerate(X)for b,y in enumerate(Y))
 assert all(not r[m0]for r in Y)
 assert all(r[p0]==(int(k==2*h) if ext else 0)for k,r in enumerate(X))
for h,extend in product([1,4,14,23],range(2)):chart(h,bool(extend))
r=dict(source=sha256(p.read_bytes()).hexdigest(),independent_raw_signed_groups=len(S),grouped_terms=len(E)//2,
       all_12_grouped_terms_are_opposite_compensation=True,
       source_endpoint_terms_dropped=dict((str(k),v)for k,v in discard.items()),
       sparse_chart_sizes_tested=[1,4,14,23])
q=Path('verify-D1242-E-one-sided-margin-stencil.json');s=json.dumps(r,indent=2)+'\n';q.write_text(s);print(sha256(s.encode()).hexdigest())
