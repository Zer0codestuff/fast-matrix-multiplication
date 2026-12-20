#!/usr/bin/env python3
"""Verified common-inner/outer symmetry on rank-one anchor dyads and native outer correction blocks."""
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,json
P=Path('.')
def xor(X):
 x=0
 for u in X:x^=u
 return x
def bits(u):
 while u:
  j=u&-u;u^=j
  yield j.bit_length()-1
def act(a,L):return xor(L[i] for i in bits(a))
def lin(P,Q):
 B={}
 for a,b in zip(P,Q):
  while a:
   k=a.bit_length()-1
   if k not in B:B[k]=(a,b);break
   u,v=B[k];a^=u;b^=v
  if not a and b:raise AssertionError
 assert len(B)==4
 def val(a):
  x=0
  while a:
   u,v=B[a.bit_length()-1];a^=u;x^=v
  return x
 Z=[val(1<<j) for j in range(4)]
 assert len({act(x,Z) for x in range(16)})==16
 assert all(act(x,Z)==y for x,y in zip(P,Q))
 return Z
def main(a):
 F=[tuple(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[:7]]
 G0=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[8:]]
 G=[frozenset(zip(t[::3],t[1::3])) for t in G0];GG=set(G);assert len(GG)==36
 M=[list(map(int,l.split())) for l in (P/'strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]]
 H=json.loads((P/'strassen_nested_quota3_eight_geometry_m0.json').read_text())
 D=[]
 for I in M:
  A,B=I[:4],I[4:];assert {frozenset((act(a,A),act(b,B)) for a,b in g) for g in G}==GG
  D.append((0,A,B,list(range(7))))
 for p in H['outer']:
  if list(p)==list(range(7)):continue
  A,B,C=[lin([t[m] for t in F],[F[i][m] for i in p]) for m in range(3)]
  D.append((1,A,B,p))
 def fmove(s,L,i):
  if i:return sum(act((s>>(4*i))&15,L)<<(4*i) for i in range(4))
  return xor(((s>>(4*j))&15)<<(4*k) for j in range(4) for k in bits(L[j]))
 def move(Q,gen):
  i,A,B,p=D[gen];x,y=Q;return fmove(x,A,i),fmove(y,B,i)
 def k(a,b):return sum(a<<(4*j) for j in bits(b))
 zero={(k(A,a),k(B,b)) for A,B,C in F for a,b in product(range(1,16),repeat=2)}
 pri=set()
 if a.known:
  for l in Path(a.known).open():
   t=l.split()
   if t and t[0]=='anchor' and t[-1]=='1':pri.add(tuple(map(int,t[1:3])))
 want=set()
 for l in Path(a.cases).open():
  if not l.startswith('pair '):continue
  t=l.split();want.add(tuple(map(int,t[1:3])))
 rem=want-zero
 reps=[];moves=[];hist=Counter()
 while rem:
  root0=min(rem);Q=[root0];A={root0:()}
  for x in Q:
   for j in range(len(D)):
    y=move(x,j)
    if y not in A:A[y]=A[x]+(j,);Q.append(y)
  assert 1296%len(A)==0
  hit=A.keys()&rem
  possible=A.keys()&pri
  root=min(possible) if possible else root0
  if not possible:reps.append(root)
  J={root:()};T=[root]
  for x in T:
   for j in range(len(D)):
    y=move(x,j)
    if y not in J:J[y]=J[x]+(j,);T.append(y)
  assert J.keys()==A.keys()
  for x in sorted(hit):moves.append((*x,*root,len(J[x]),*J[x]))
  hist[len(hit)]+=1
  rem.difference_update(hit)
 print('requested',len(want),'zero',len(want&zero),'nonzero',len(moves),'new representatives',len(reps),'covered orbit sizes',dict(hist))
 Path(a.out+'.in').write_text(''.join(f'{a} {b}\n' for a,b in reps))
 Path(a.out+'.trans').write_text(f'{len(D)}\n'+''.join(' '.join(map(str,(i,*A,*B,*p)))+'\n' for i,A,B,p in D)+''.join(' '.join(map(str,z))+'\n' for z in moves))
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--cases',required=True);p.add_argument('--known');p.add_argument('--out',required=True)
 main(p.parse_args())
