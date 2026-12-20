#!/usr/bin/env python3
"""Matrix-valued degree-one/two contractions when the middle leg is homothetic."""
from pathlib import Path
from itertools import combinations_with_replacement
import json,sys,math
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from fractional_term_graph import primitive,PATTERNS,cycle_trace,multiply_mod
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val,mul
A={name:(length,S,E) for name,edge,high,length,S,E in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'))}
B={name:(ids,S) for name,ids,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))};R=[]

def matprod(L,d=None):
 J=tuple(int(i==j) for i in range(4) for j in range(4))
 for X in L:J=multiply_mod(J,X,d) if d is not None else mul(J,X,4)
 return J

def open_edges(T,E):
 W=primitive(T);D={(i,j) for i,j,*t in E};ext=[]
 for i,(w,V) in enumerate(W):
  L=[V[1],V[2],V[0]];x=[w*a for a in matprod(L)]
  if min(val(q) for q in x)<0:
   if (i,i) not in D:
    j=next(j for j,q in enumerate(x) if val(q)<0);ext.append((i,i,'single',j,str(x[j])))
 for i,j in combinations_with_replacement(range(len(T)),2):
  if (i,j) in D:continue
  wi,A=W[i];wj,B=W[j];z=wi*wj;n=val(z);M=(A,B)
  if n>=0:continue
  d=1<<(-n);hit=None
  for h,plan in enumerate(PATTERNS):
   if hit is not None:break
   for c,L in enumerate(plan):
    if hit is not None:break
    for k,(m,v) in enumerate(L):
     if m!=1:continue
     J=L[k:]+L[:k];A0=[M[v][m] for m,v in J]
     C=[ [M[v][m] for m,v in l] for q,l in enumerate(plan) if q!=c]
     g=math.prod(cycle_trace(A,d) for A in C)%d
     Y=matprod(A0,d)
     e=next((k for k,y in enumerate(Y) if g*y%d),None)
     if e is None:continue
     s=z*math.prod(cycle_trace(A) for A in C)*matprod(A0)[e];assert val(s)<0
     hit=(i,j,h,c,k,e,str(s));break
  if hit is not None:ext.append(hit)
 return ext

for name,T in catalog():
 if name not in A:continue
 mx,_,E=A[name];I,_=B[name];W=sum(1<<j for j in I);H=[j for j in range(48) if not(W>>j&1)];adj=[0]*48;loops=0
 Additional=open_edges(T,E)
 for i,j,*t in [*E,*Additional]:
  if i==j:loops|=1<<i
  else:adj[i]|=1<<j;adj[j]|=1<<i
 assert all(not(adj[j]&W) and not(loops>>j&1) for j in I)
 V=[(0,W)]
 for j in H:
  if not(loops>>j&1):V.extend((k|(1<<j),z&~adj[j]) for k,z in V[:] if not(k&adj[j]))
 U=[[ (s,sum(1<<j for j in ids)) for s,ids in stable_subsets(T,I,m)] for m in (0,2)]
 S={a&b:(s,t) for s,a in U[0] for t,b in U[1]}
 best=max(((k|(z&v)).bit_count(),S[v],k,z&v) for v in S for k,z in V)
 print(name,'new matrix edges',len(Additional),'valid bad subsets',len(V),'upper integral',best[0],flush=True)
 R.append((name,len(Additional),len(V),best,Additional))
(P/'strassen_nested_middle_leg_open_contractions_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
