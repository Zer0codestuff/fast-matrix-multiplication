#!/usr/bin/env python3
"""Independent tree, incidence-count, gamma orientation, and layer routing checks."""
from itertools import product,combinations,permutations
from pathlib import Path
from hashlib import sha256
from math import comb
from fractions import Fraction
import json

def tree(h,a):
 d=2*h+1;w=[1]*(h+1)+[-1]*h
 m=[h+1+(a+r)%h for r in range(h)]
 edges=[(m[i],m[i+1])for i in range(h-1)]+[(j,m[j%h])for j in range(h+1)]
 E={i:{}for i in range(d)};P={i:{}for i in range(d)}
 for k,(i,j)in enumerate(edges):
    E[i][k]=1;E[j][k]=-w[i]*w[j]
    L={i}
    while True:
       n=L|{x for g,(r,s)in enumerate(edges)if g!=k and (r in L or s in L)for x in [r,s]}
       if n==L:break
       L=n
    assert j not in L
    q=i
    if sum(w[x]for x in L):L=set(range(d))-L;q=j
    assert sum(w[x]for x in L)==0 and w[q]==-1
    for x in L:P[x][k]=w[q]*E[q][k]
 assert all(sum(w[i]*E[i].get(r,0)*P[i].get(s,0)for i in range(d))==(r==s)for r,s in product(range(d-1),repeat=2))
 assert all(sum(w[x]*E[x].get(r,0)for x in range(d))==sum(w[x]*P[x].get(r,0)for x in range(d))==0 for r in range(d-1))
 return E,P,{frozenset((i,j))for i,j in edges if w[i]!=w[j]}

def layer(E,P,M):
 q={}
 for a,b,w in M:
    for (i,u),(j,v) in product(E[a].items(),P[b].items()):
       q[i,j]=q.get((i,j),0)+w*u*v
 return max(map(abs,q.values()),default=0)

def audit(h):
 d=2*h+1;w=[1]*(h+1)+[-1]*h
 W=[tree(h,i)for i in range(3)]
 N=0;cnt={}
 for a,b,c in combinations(range(d),3):
   sets=[frozenset((a,b)),frozenset((a,c)),frozenset((b,c))]
   k=sum(any(s in Z[2]for s in sets)for Z in W)
   cnt[k]=cnt.get(k,0)+1;N+=4*(1<<k)
   for cyc in permutations([a,b,c]):
      for i in range(3):
         j=(i+1)%3
         u=layer(W[i][0],W[j][1],list(zip(cyc,cyc[1:]+cyc[:1],[1]*3)))
         assert u==(2 if any(s in W[i][2]for s in sets)else 1)
 assert N==4*comb(d,3)+4*(3*(h+1)*(d-2)+6*h+9-3)
 R=0
 for a,b in combinations(range(d),2):
    Q=[]
    for i in range(3):
       X,P,Z=W[i][0],W[(i+1)%3][1],W[i][2]
       assert layer(X,P,[(a,a,w[b]),(b,b,w[a])])==1
       r=layer(X,P,[(a,b,1),(b,a,1)])
       assert r==(2 if frozenset((a,b)) in Z else 1);Q.append(r)
    R+=2*(sum(Q[i]*Q[(i+1)%3]for i in range(3))+(2 if w[a]==w[b]else 0))
 assert R==10*h*h+6*h*(h+1)+12*(h+1)
 total=N+R+2*d**3+7*(d*d-d)+10*(h+1)+9*h
 n=4*h
 assert total== Fraction(n**3,3)+Fraction(23,4)*n*n+Fraction(293,12)*n+36
 return dict(h=h,n=n,active=total,distinct=N,distinct_hist=cnt,repeat=R)
# In the local gamma trace, only the two pure diagonal cycles have net gamma.
for a,b,c in product(range(2),repeat=3):
    expo=int(a==b==0)-int(b==0 and c==1)+int(c==a==1)
    assert expo==int(a==b==c)
A=[audit(h)for h in [3,4,5,7,19]]
assert A[-1]['active']==181429 and 181429**250<76**699 and 8**699<336**250
q=Path('../astra-E/integral-pan-ternary/README.md')
s=json.dumps(dict(scope='tree and coefficient-layer incidence, local gamma, repeated formula and closed count',
                  source_pin=sha256(q.read_bytes()).hexdigest(),fixtures=A),indent=2)+'\n'
r=Path('verify-D1190-E-uniform-ternary-Pan-tree-audit.json');r.write_text(s)
print(s,sha256(s.encode()).hexdigest())
