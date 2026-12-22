#!/usr/bin/env python3
"""Independent free ordered-word and full affine route audit."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
L=((-1,1,1,0),(-1,0,1,0),(1,-1,-1,-1),(0,0,1,0),(0,0,0,1),(0,1,0,0),(1,-1,0,0))
R=((0,1,1,-1),(-1,-1,-1,1),(0,1,0,-1),(1,0,0,0),(0,1,0,0),(0,0,1,-1),(0,0,1,0))
weights=((1,1,0,1,0,-1,0),(0,0,0,1,1,0,0),(1,0,1,0,1,0,1))
E=[{(0,0):1,(1,1):1},{(2,0):1,(3,1):1},{(2,2):1,(3,3):1}]
D=[]
for k,W in enumerate(weights):
 T={(i,j):sum(W[t]*L[t][i]*R[t][j] for t in range(7)) for i,j in product(range(4),repeat=2)}
 assert T=={(i,j):E[k].get((i,j),0) for i,j in product(range(4),repeat=2)}
 Z={(i,j):sum(W[t]*L[t][i]*R[t][j] for t in range(5))-E[k].get((i,j),0) for i,j in product(range(4),repeat=2)}
 D.append({f'{"abcd"[i]}{"uvwx"[j]}':s for (i,j),s in Z.items() if s})
assert D==[{'bw':1,'bx':-1},{},{'aw':-1,'bw':1}]
def tables(h):
 q=3**h
 def seq(i):return [(i//3**j)%3 for j in range(h)]
 def enc(v):return sum(3**j*(x%3) for j,x in enumerate(v))
 if h==1:modp=[0]
 if h==2:modp=[1,0]
 if h==3:modp=[-1,-1,0]
 M=[];A=[]
 for i in range(q):
  x=seq(i);A.append([enc([a+b for a,b in zip(x,seq(y))]) for y in range(q)])
  row=[]
  for j in range(q):
   y=seq(j);T=[0]*(2*h-1)
   for a,b in product(range(h),repeat=2):T[a+b]+=x[a]*y[b]
   for r in range(2*h-2,h-1,-1):
    for d,c in enumerate(modp):T[r-h+d]-=c*T[r]
   row.append(enc(T[:h]))
  M.append(row)
 for x in range(1,q):assert sorted(M[x])==list(range(q))
 return q,A,M,[A[x].index(0) for x in range(q)]
details={}
for h in (1,2,3):
 q,A,M,N=tables(h)
 typ=lambda x:min(x,N[x])
 def incid(c,x):a,b=c;return x,A[M[a][x]][b]
 def paths(s,t):
  nu=M[s][t]
  for a,b in product(range(q),repeat=2):
   line=a,b
   center=(A[a][s],A[A[b][nu]][N[M[s][a]]])
   f=incid(line,A[a][N[t]])
   r=(a,A[A[M[a][a]][b]][nu])
   assert incid(center,f[0])==f and incid(center,r[0])==r and incid(line,r[0])!=r
   # Direct inverse of the three routes on left slopes/intercepts.
   aa,bb=center
   a0=A[aa][N[s]]
   b0=A[A[bb][N[nu]]][M[s][a0]]
   assert (a0,b0)==line
   yield ((line,f),(center,f),(center,r))
 valid=0;matches=0;packed=[];T=set()
 for s,t in product(range(1,q),repeat=2):
  e=A[s][t];U={typ(s),typ(t),typ(e)}
  if len(U)!=3 or 0 in U:continue
  valid+=1
  K=[set() for i in range(3)]
  E0=(N[t],N[e],N[s])
  for P in paths(s,t):
   for j,(c,y) in enumerate(P):
    assert y==incid(c,A[c[0]][E0[j]]) and (c,y) not in K[j]
    K[j].add((c,y));matches+=1
  assert [len(x) for x in K]==[q*q]*3
  if T.isdisjoint(U):packed.append((s,t));T|=U
 B=set();banks=set()
 for s,t in packed:
  for s0,t0 in [(s,t),(N[s],N[t])]:
   for P in paths(s0,t0):
    for z in P:
     assert z not in B
     B.add(z)
    banks.add((P[0][0],P[-1][1]))
 assert len(B)==6*len(packed)*q*q
 assert len(banks)==len({M[s][t] for s,t in packed})*q*q
 assert len(B)+sum(typ(x) not in T for x in range(q))*q*q==q**3
 details[q]={'valid_oriented_parameters':valid,'affine_outputs_with_full_inverses':matches,
             'greedy_disjoint_triples':len(packed),'checked_mask_partition':q**3,
             'shared_path_products':10*len(packed)*q*q+2*len(banks)+2*(q**3-len(B)),
             'signed_types_used':sorted(T)}
Q=Path(__file__).resolve().parent
(Q/'independent_path_audit_result.json').write_text(json.dumps({'terminal_errors':D,'ordered_coeffs':48,'geometry':details},indent=2)+'\n')
print(json.dumps(details,separators=(',',':')))
