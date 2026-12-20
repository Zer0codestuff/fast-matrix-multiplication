#!/usr/bin/env python3
"""Compute verified per-footprint symmetry reduction of literal repeated anchor pairs."""
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,json
from strassen_nested_quota3_anchor_orbits import act,lin,bits
P=Path('.')
def compose(A,B):return tuple(act(v,B) for v in A)
def main(args):
 F=[tuple(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[:7]]
 G0=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[8:]]
 G=[list(zip(row[::3],row[1::3],row[2::3])) for row in G0]
 Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
 assert len(Ix)==36
 gens=[]
 for l in (P/'strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
  n=list(map(int,l.split()));A,B=tuple(n[:4]),tuple(n[4:]);C={0:0}
  for g in G:
   h=[(act(a,A),act(b,B),c) for a,b,c in g]
   k=Ix[frozenset((a,b) for a,b,c in h)]
   D={(a,b):c for a,b,c in G[k]}
   for a,b,c in h:
    q=D[a,b]
    assert c not in C or C[c]==q
    C[c]=q
  assert len(C)==16 and len(set(C.values()))==16
  assert all(C[a^b]==C[a]^C[b] for a,b in product(range(16),repeat=2))
  gens.append((A,B,tuple(C[1<<i] for i in range(4))))
 I=(1,2,4,8)
 V=[(I,I,I)];S={(I,I,I)}
 for u in V:
  for v in gens:
   w=tuple(compose(a,b) for a,b in zip(u,v))
   if w not in S:V.append(w);S.add(w)
 assert len(V)==216
 U=[]
 H=json.loads((P/'strassen_nested_quota3_eight_geometry_m0.json').read_text())
 for p in H['outer']:
  A,B,C=[lin([t[m] for t in F],[F[i][m] for i in p]) for m in range(3)]
  U.append((tuple(p),tuple(A),tuple(B)))
 assert len(U)==6
 def a16(x,M,outer):
  if outer:return sum(act((x>>(4*j))&15,M)<<(4*j) for j in range(4))
  y=0
  for j in range(4):
   for k in bits(M[j]):y^=((x>>(4*j))&15)<<(4*k)
  return y
 def picked(f):
  for A,B,C in V:
   s=[sum(1<<act(x,C) for x in bits(v)) for v in f]
   for p,E,F in U:
    if all(s[i]==f[p[i]] for i in range(7)):yield A,B,E,F
 cases=[];N=0;bad=0;before=0;after=0
 for l in Path(args.cases).open():
  tag,*t=l.split();x=list(map(int,t))
  if tag=='profile':cases.append((l,x,[]))
  else:assert tag=='pair';cases[-1][2].append((l,x))
 with Path(args.out).open('w') as F:
  for line,x,P0 in cases:
   assert x[-1]==len(P0)
   F.write(line)
   f=x[:7];U0={tuple(t[:4]) for l,t in P0}
   chosen=set(); rem=set(U0);g=list(picked(f))
   assert len(g)==1296//x[7],(x[7],len(g))
   while rem:
    z=min(rem);chosen.add(z);orb=set()
    a,b,c,d=z
    for A,B,E,H in g:
     u,v,x,y=(a16(a16(a,A,False),E,True),a16(a16(b,B,False),H,True),a16(a16(c,A,False),E,True),a16(a16(d,B,False),H,True))
     w=(u,v,x,y) if u<x else (x,y,u,v)
     assert w in U0,(f,z,w)
     orb.add(w)
    rem.difference_update(orb)
   for l,x in P0:
    flag=tuple(x[:4]) in chosen
    F.write(l.strip()+' '+str(int(flag))+'\n')
    before+=1;after+=flag
   N+=1
 print('footprint orbits',N,'oriented options',before,'marked',after)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--cases',required=True);p.add_argument('--out',required=True)
 main(p.parse_args())
