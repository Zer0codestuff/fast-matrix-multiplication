"""Exact rational compression of scalar rank strata modulo the rank-one span."""
import collections,itertools,json,random
from fractions import Fraction as Q
import sympy as sp
F=json.load(open('FMM-A846-rational-scalar-rank1-locus.json'))['result']+json.load(open('FMM-A845-rational-scalar-lowrank-locus.json'))['result']
def canonical(B):
 if not B:return ()
 R,_=sp.Matrix(B).rref()
 return tuple(tuple(Q(x)for x in v)for v in R.tolist()if any(v))
def mod(v,B):
 v=list(v)
 for x in B:
  i=next(i for i,t in enumerate(x)if t)
  c=v[i]
  if c:v=[z-c*y for z,y in zip(v,x)]
 return tuple(v)
def maximum(L):
 out=[]
 for X in sorted(set(L),key=lambda B:(-len(B),B)):
  if not any(all(not any(mod(x,B))for x in X)for B in out):out.append(X)
 return out
S=[]
for p in F:
 assert not p['unresolved'] and not p['pending']
 S.append((p['rank'],maximum([canonical([[Q(x)for x in v]for v in w])for w in p['certified']])))
Z=canonical([x for r,L in S if r==1 for B in L for x in B]);assert len(Z)==7
i0=[i for i in range(11)if i not in {next(i for i,t in enumerate(v)if t)for v in Z}]
def rem(v):
 v=mod(v,Z);return [v[i]for i in i0]
out=[]
for r,L in S:
 P=[canonical([rem(x)for x in w])for w in L]
 Q0=maximum(P)
 print(r,'maximal components',len(L),'dim',dict(collections.Counter(map(len,L))),
       'maximal quotient images',len(Q0),'dims',dict(collections.Counter(map(len,Q0))),
       'full quotient covers',sum(len(q)==4 for q in P),flush=True)
 out.append(dict(rank=r,components=L,projected_maximals=Q0,quotient_dimensions=collections.Counter(map(len,P))))
 r3=Q0 if r==3 else None
V=[list(map(Q,v))for v in itertools.product([-1,0,1],repeat=4)if any(v)and any(not any(mod(v,B))for B in r3)]
adj=[set(j for j,w in enumerate(V)if j>i and any(not any(mod([x-y for x,y in zip(v,w)],B))for B in r3))for i,v in enumerate(V)]
total=0;qex=None
def rec(H,L):
 global total,qex
 if qex:return
 total+=1
 if len(H)==4:
  qex=[V[j]for j in H];return
 for i in sorted(L):
  if len(canonical([V[j]for j in H]+[V[i]]))==len(H)+1:rec(H+[i],L&adj[i])
  if qex:return
rec([],set(range(len(V))))
print('finite signed sample',len(V),'independent rank3 quotient difference clique',qex,'nodes',total,flush=True)
with open('FMM-A847-lowrank-locus-mod-rankone.json','x')as file:
 json.dump(dict(rankone_span=Z,quotient_coordinates=i0,results=out,signed_quotient_sample_clique=qex),file,indent=2,default=str);file.write('\n')
