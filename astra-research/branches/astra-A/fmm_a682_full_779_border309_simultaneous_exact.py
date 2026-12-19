"""Independently verify one simultaneous 309-term polynomial family in the complete physical tensor."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from functools import reduce
from pathlib import Path
import math,json,hashlib
from fmm_a507_integer_macro_linear_lift_independent import expand

A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open(A['base']));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
R=json.load(open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json'));S=R['terms'];D=[49,63,63]
def supp(A):return [(j,x)for j,x in enumerate(A)if x]
def lift(F,C):
 L=defaultdict(Counter)
 for i,Z in enumerate(F):
  for e,v in Z:
   for j,w in supp(C[i]):L[j][e]+=v*w
 return [[(e,v)for e,v in sorted(L[i].items())if v]for i in range(len(C[0]))]
def lprod(F):
 for (i,u),(j,v),(k,w)in product(*([[ (i,U) for i,U in enumerate(z)if U ]for z in F])):
  for (p,a),(q,b),(r,c)in product(u,v,w):yield p+q+r,(i,j,k),a*b*c
def absolute(F):
 v=[min(e for Q in x for e,a in Q)for x in F]
 m=[-e for e in v];m[0]+=3-sum(m)
 assert 3+sum(v)>=0
 return [[[(e+b,a)for e,a in Q]for Q in x]for x,b in zip(F,m)]
A0=set(i for x in Q['cores']for i in x['slots']);assert len(A0)==60
Y=defaultdict(Counter)
R1=defaultdict(Counter);B0=[]
for block in range(4):
 U=P[0][6*block:6*block+6];W=P[2][6*block:6*block+6]
 V=P[1][9*block:9*block+9]if block<3 else [[sum(P[1][9*j+i][k]for j in range(3))for k in range(63)]for i in range(9)]
 L=[]
 for a,b,c in S:
  Z=[lift(c,W),lift(b,V),lift(a,U)]
  F=absolute(Z);assert all(e>=0for f in F for q in f for e,z in q)
  L.append(F)
  for p,t,v in lprod(F):Y[p][t]+=v
 B0.append(L)
 # Independent coefficient-level pushforward, without lifting the 14 rank-one Laurent terms.
 for p,F in R['by_power'].items():
  for a,b,c,v in F:
   for((i,d),(j,e),(k,f))in product(supp(W[c]),supp(V[b]),supp(U[a])):R1[int(p)+3][i,j,k]+=v*d*e*f
R1={p:{k:v for k,v in x.items()if v}for p,x in R1.items()}
Y={p:{k:v for k,v in x.items()if v}for p,x in Y.items()if any(x.values())}
assert R1==Y
numeric_anchors=[tuple(O[k][i]for k in 'uvw')for i in range(313)if i not in A0]
assert len(numeric_anchors)==253 and sum(len(q)for q in B0)==56
const=Counter(Y[3]);const.update(expand(numeric_anchors));const={t:v for t,v in const.items()if v}
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in product(range(7),range(7),range(9))}
assert const==truth
powers=sorted(Y);assert powers==[3,4,5,6,8]
stats={p:dict(nonzero=len(Y[p]),content=reduce(math.gcd,map(abs,Y[p].values()),0))for p in powers}
# In particular the first derivative is nonzero even after reduction at every characteristic.
assert stats[4]['content']==1
print('309 terms, polynomial t^3 T + t^4 D1 + t^5 D2 + t^6 D3 + t^8 D5, raw check')
print(stats)
with open('FMM-A682-full-779-border309-simultaneous-exact.json','x')as f:
 json.dump(dict(shape=[7,7,9],rank_budget=309,scale_power=3,error_order=1,normalized_error_degree=5,polynomial_degree=8,
  macro_polynomial_terms=B0,plain_anchor_indices=[i for i in range(313)if i not in A0],physical_anchor_source=A['base'],
  master_integer_coefficients=stats,expanded_truth_count=len(truth),checked_equations=49*63*63,
  source=R['source'],source_page=R['source_page'],
  source_sha=hashlib.sha256(Path(A['base']).read_bytes()).hexdigest()),f,separators=(',',':'));f.write('\n')
