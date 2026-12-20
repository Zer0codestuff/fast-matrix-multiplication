#!/usr/bin/env python3
"""Direct stabilizer/pair exchange transport of all five-occupied-leaf literal anchors."""
from pathlib import Path
from itertools import permutations
from collections import Counter,defaultdict
from functools import lru_cache
import json
from strassen_nested_quota3_anchor_orbits import lin,act,bits,xor
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=list(map(tuple,D[:7]));G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]];GG=set(G)
Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
H={i:tuple(f) for i,(f,w,d,s) in enumerate(json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'])}
A0=json.load(open('strassen_nested_quota3_eight_geometry_m0.json'))['outer'];Id=(1,2,4,8);O0=tuple(range(7));Outer=[];Inner=[]
for p in A0:
 p=tuple(p);A,B,C=[lin([t[m] for t in F],[F[i][m] for i in p]) for m in range(3)]
 assert [(act(a,A),act(b,B),act(c,C)) for a,b,c in F]==[F[i] for i in p]
 Outer.append((p,tuple(A),tuple(B)))
for l in Path('strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
 t=list(map(int,l.split()));A,B=t[:4],t[4:];C={0:0}
 for g in G:
  h=[(act(a,A),act(b,B),c) for a,b,c in g];i=Ix[frozenset((a,b) for a,b,c in h)];L={(a,b):c for a,b,c in G[i]}
  for a,b,c in h:
   v=L[a,b];assert c not in C or C[c]==v;C[c]=v
 CI=tuple(C[1<<i] for i in range(4));assert [act(i,CI) for i in range(16)]==[C[i] for i in range(16)]
 assert {frozenset((act(a,A),act(b,B),act(c,CI)) for a,b,c in g) for g in G}==GG
 Inner.append((tuple(A),tuple(B),CI))
for p in permutations(range(7)):
 try:A,B,C=[lin([t[m] for t in F],[F[i][j] for i in p]) for j,m in enumerate((1,0,2))]
 except AssertionError:continue
 assert [(act(b,A),act(a,B),act(c,C)) for a,b,c in F]==[F[i] for i in p]
 assert {frozenset((act(b,A),act(a,B),act(c,C)) for a,b,c in g) for g in G}==GG
 SW=(p,tuple(A),tuple(B),tuple(C));break

def mul(L,M):return tuple(act(v,L) for v in M)
def ct(A,B):return tuple(mul(a,b) for a,b in zip(A,B,strict=True))
Q=[(Id,Id,Id)];seen=set(Q)
for v in Q:
 for g in Inner:
  x=ct(g,v)
  if x not in seen:seen.add(x);Q.append(x)
assert len(Q)==216
Gen=[]
for p,A,B in Outer:
 for X,Y,Z in Q:
  Gen.append((0,p,A,B,X,Y,Z))
  p0,A0,B0,C0=SW
  Gen.append((1,tuple(p[j] for j in p0),mul(A,A0),mul(B,B0),mul(X,A0),mul(Y,B0),mul(Z,C0)))
assert len(set(Gen))==2592
@lru_cache(maxsize=200000)
def fmove(s,L,I):
 return xor((act((s>>(4*i))&15,L))<<(4*j) for i in range(4) for j in bits(I[i]))
def geom(f,g):
 t,p,A,B,I,J,C=g;fx=[0]*7
 for e,x in enumerate(f):fx[p[e]]=sum(1<<act(a,C) for a in bits(x))
 return tuple(fx)
def move(w,g):
 t,p,A,B,I,J,C=g;xy=[(y,x) if t else (x,y) for x,y in w]
 return tuple(sorted((fmove(x,A,I),fmove(y,B,J)) for x,y in xy))
T0=defaultdict(dict);num=Counter()
for l in open('strassen_nested_quota4_nine_five_leaf_anchors_m0.txt'):
 i,a,b,c,d,p,*g=map(int,l.split());index=num[i];num[i]+=1
 key=tuple(sorted(((a,b),(c,d))));assert key not in T0[i];T0[i][key]=index
assert sum(num.values())==15984 and len(num)==15
Inv={H[i]:i for i in num}
Ops={i: [(Inv[h],k) for k,g in enumerate(Gen) if (h:=geom(H[i],g)) in Inv] for i in num}
U={(i,j) for i,D in T0.items() for j in D.values()};R=[];W=[]
for i in sorted(T0):
 for w,j in T0[i].items():
  if (i,j) not in U:continue
  q={}
  for k,g in Ops[i]:
   x=move(w,Gen[g]);s=T0[k][x];q.setdefault((k,s),g)
  assert (i,j) in q and q.keys()<=U
  U-=q.keys();R.append((i,j));W.extend((k,s,i,j,g) for (k,s),g in q.items())
assert not U and len(W)==15984
print('five-occupied-leaf literal anchors',sum(num.values()),'representatives',len(R),'by geometry',dict(sorted(Counter(i for i,j in R).items())))
Path('strassen_nested_quota4_nine_five_leaf_anchor_reps_m0.in').write_text(''.join(f'{i} {j}\n' for i,j in R))
Path('strassen_nested_quota4_nine_five_leaf_anchor_orbits_m0.json').write_text(json.dumps({'generators':Gen,'reps':R,'coverage':W},separators=(',',':'))+'\n')
