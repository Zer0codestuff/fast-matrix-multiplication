#!/usr/bin/env python3
"""Exact scalar gauge invariants on B's partial-projector curve over Q_2."""
from pathlib import Path
from collections import Counter
from itertools import product,combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
import json,sys,math
P=Path(__file__).resolve().parent
K=P.parent.parent/'rank48-public'; B=P.parent.parent.parent/'astra-B'
sys.path[:0]=[str(K),str(B)]
from slp_tools import parse,calc
from fractional_term_graph import PATTERNS,independent_exact,packing_lower
from rational_rank48_small_exchange import catalog
from audit_integrality import counts,target,transpose
from residual_public_rank16_dyadic_curves import v2
C=json.load(open(B/'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json'));L=set(C['partial_slots'])
get=lambda p:calc(parse(p,16,48))[1]
Q=[get(B/'sources'/'201_L.slp'),get(B/'sources'/'201_R.slp'),list(map(transpose,get(B/'201-Pt.slp')))]
Ts=list(zip(*Q,strict=True))
T0=next(t for nm,t in catalog() if nm=='4x4x4_48_201')
assert counts(Ts)==target() and len(Ts)==48
def signature(T):
 from fractional_term_graph import primitive
 z=primitive([T])[0];s,M=z
 for V in M:
  if next(v for v in V if v)<0: V[:]=[-v for v in V];s=-s
 return s,M
assert [signature(T) for T in Ts]==[signature(T) for T in T0]
G=tuple([[F(x) for x in l] for l in R] for R in C['projectors'])
def app(A,v):return [sum(a*b for a,b in zip(w,v)) for w in A]
def affine(k,i):
 v=list(Ts[i][k])
 if k>=2 or i not in L:return {0:v}
 a=app(G[k],v);b=[x-y for x,y in zip(v,a)];return {0:b,(-1 if k==0 else 1):a}
T=[[affine(k,i) for k in range(3)] for i in range(48)]
D=math.lcm(*(x.denominator for Y in T for X in Y for A in X.values() for x in A))
M=[[{e:tuple(int(x*D) for x in V) for e,V in P.items()} for P in A] for A in T]
vD=v2(D)
def padd(A,B):
 X=A.copy()
 for e,c in B.items():X[e]=X.get(e,0)+c
 return {e:c for e,c in X.items() if c}
def pmul(A,B):
 X={}
 for e,c in A.items():
  for f,d in B.items():X[e+f]=X.get(e+f,0)+c*d
 return {e:c for e,c in X.items() if c}
def addmat(A,B):return tuple(x+y for x,y in zip(A,B))
def mat(A,B):return tuple(sum(A[4*i+k]*B[4*k+j] for k in range(4)) for i,j in product(range(4),repeat=2))
@lru_cache(None)
def matseq(seq):
 if len(seq)==1:return M[seq[0][1]][seq[0][0]]
 A=matseq(seq[:-1]);k,j=seq[-1];B=M[j][k];P={}
 for e,x in A.items():
  for f,y in B.items():P[e+f]=addmat(P.get(e+f,(0,)*16),mat(x,y))
 return {e:x for e,x in P.items() if any(x)}
def tr(seq):return {e:c for e,w in matseq(seq).items() if (c:=sum(w[5*j] for j in range(4)))}
# Independently verify all Laurent coefficients of the full target.
from collections import defaultdict
V=defaultdict(int)
for X in M:
 for (e,A),(f,B0),(g,C0) in product(*(a.items() for a in X)):
  for (i,x),(j,y),(k,z) in product(*[[p for p in enumerate(A0) if p[1]] for A0 in (A,B0,C0)]):V[e+f,i,j,k]+=x*y*z
assert {k:v for k,v in V.items() if v}=={(0,i,j,k):D**3 for i,j,k in product(range(16),repeat=3) if j//4==i%4 and k//4==j%4 and k%4==i//4}
print('baseline literal term alignment, projector Laurent 4,096 equalities checked; denominator',D,flush=True)
e0={}; witnesses={}
normal=lambda p,n:tuple(sorted((e,c,v2(c)-n*vD) for e,c in p.items() if c))
for i,j in combinations_with_replacement(range(48),2):
 S={}
 if i==j:
  U=normal(tr(tuple((k,i) for k in range(3))),3)
  if U:S[U]='single'
 for h,f in enumerate(PATTERNS):
  V={0:1}
  for cyc in f:V=pmul(V,tr(tuple((k,(i,j)[q]) for k,q in cyc)))
  U=normal(V,6)
  if U:S[U]=h
 if S:
  witnesses[i,j]=[(U,h) for U,h in S.items()]
  if i not in L and j not in L:
   good=next(((U,h) for U,h in S.items() if len(U)==1 and U[0][2]<0),None)
   if good:e0[i,j]=good
from functools import cache
@cache
def maximum(E):return independent_exact(48,E)
fix=tuple(sorted(e0));sol=maximum(fix)
print('frozen incompatible edges',len(e0),'independent maximum',len(sol[0]),flush=True)
# At fixed valuation t=2^v u, use v2 polynomial evaluation on each odd u-ball.
def status(W,v,r,k):
 a=min(e for e,c,z in W);m=min(z+v*e for e,c,z in W)
 X=[0]*(max(e for e,c,z in W)-a+1)
 for e,c,z in W:
  h=v2(c);assert h>=0
  X[e-a]=(c>>h)<<(z+v*e-m)
 c=[sum(X[j]*math.comb(j,i)*r**(j-i) for j in range(i,len(X))) for i in range(len(X))]
 z0=v2(c[0]) if c[0] else 10**6
 q=min((v2(t)+i*k for i,t in enumerate(c) if i and t),default=10**6)
 lo=m+min(z0,q);hi=m+z0 if z0<q else 10**6
 return lo,hi
def tail(W,v):
 X=sorted(W);i=0 if v>0 else len(X)-1;e,c,k=X[i]
 # Unique extremal Laurent degree dominates for every larger |valuation|.
 if any(z+d*v<=k+e*v for d,w,z in X if d!=e):return False
 return k+e*v<0 and (e<=0 if v>0 else e>=0)
def exact_fixed(v,r):return tuple(i for i,j in witnesses if i==j and any(status(w,v,r,32)[1]<0 for w,h in witnesses[i,j]))
N=9;ans=[];openB=[]; certificates={}
def register(E):
 E=tuple(E)
 if E in certificates:return certificates[E]["id"]
 forced,C=packing_lower(48,E,300);S,_=maximum(E)
 assert set(forced)|{i for R in C for i in R}==set(range(48)) and sum(map(len,C))+len(forced)==48
 assert all((i,i) in E for i in forced) and all(tuple(sorted((i,j))) in E for R in C for i,j in __import__("itertools").combinations(R,2))
 tag=len(certificates);certificates[E]={"id":tag,"incompatible_pairs":E,"forced_summands":forced,"cover_cliques":C,"packing_max_integral_upper":len(C),"exact_graph_max_integral":len(S)}
 print("graph",tag,"edges",len(E),"forced",len(forced),"clique cover",len(C),"exact max",len(S),flush=True);return tag
for s in (-1,1):
 v=s*N;E=tuple(p for p,A in witnesses.items() if any(tail(W,v) for W,h in A));a,n=maximum(E)
 ans.append({'valuation_tail':v,'graph_id':register(E),'edges':len(E),'max_integral':len(a),'sample_max_compatible':a})
 print('tail',v,len(E),len(a),flush=True)
for v in range(-N+1,N):
 todo=[(1,1)]
 while todo:
  r,k=todo.pop();low=[];high=[]
  for key,A in witnesses.items():
   H=[status(W,v,r,k) for W,h in A]
   if any(hi<0 for lo,hi in H):low.append(key)
   if any(lo<0 for lo,hi in H):high.append(key)
  l,nn=maximum(tuple(low));h,mm=maximum(tuple(high))
  if len(h)==len(l) or k>=7:
   z={'valuation':v,'graph_id':register(low),'odd_center':r,'precision':k,'uniform_incompatible_edges':len(low),'possible_incompatible_edges':len(high),'max_integral_upper':len(l),'max_independent_lower':len(h),'sample_max_compatible':l}
   ans.append(z)
   if len(h)!=len(l):openB.append(z)
  else:todo.extend(((r,k+1),(r+(1<<k),k+1)))
print('ball and tail count',len(ans),'unresolved graph optima',len(openB),'max integral candidate',max(max(x.get('max_integral',0),x.get('max_integral_upper',0)) for x in ans),'caches',maximum.cache_info(),flush=True)
def native_integral(region):
    # Bound over every unit for fixed valuation; for a tail require all
    # coefficient slope sums to remain nondecreasing toward its infinity.
    v=region.get('valuation',region.get('valuation_tail'))
    is_tail='valuation_tail' in region;s=1 if v>0 else -1
    region_ok=[]
    for i,Ti in enumerate(M):
     Ti=[{e:min(v2(x)-vD for x in A if x) for e,A in V.items() if any(A)} for V in Ti]
     good=all((sum(z for e,z in Q)+v*sum(e for e,z in Q)>=0)
              and (not is_tail or s*sum(e for e,z in Q)>=0)
              for Q in product(*(a.items() for a in Ti)))
     if good:region_ok.append(i)
    return region_ok
for region in ans:
    region['integral_in_original_chart']=native_integral(region)
    want=region.get('max_integral',region.get('max_integral_upper'))
    assert len(region['integral_in_original_chart'])==want,(region,want)
print('sharp in the original chart on every region: opposing slopes do not reduce these term valuation lower bounds on either tail',flush=True)
P.joinpath('strassen_nested_partial_projector_dyadic_m0.json').write_text(json.dumps({'unchanged_slots':sorted(set(range(48))-L),'frozen_witnesses':[(i,j,W,h) for (i,j),(W,h) in e0.items()],'frozen_max_integral':len(sol[0]),'scalar_graph_partition':ans,'graph_certificates':list(certificates.values()),'unresolved_graph_optima':len(openB)},indent=1)+'\n')
