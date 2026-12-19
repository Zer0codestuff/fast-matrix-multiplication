"""Unique far-pair dictionary: solve all target slices, then use exact matrix-rank cost per compressed color."""
from collections import defaultdict
import json
from fmm_a478_coupled_macro_substitution_closure import rank

F=defaultdict(list)
phase={}
for l in open('FMM-A640-native-seven-far-shared-four-grade.log'):
 p=l.split()
 if p[0]=='GRADE':phase[int(p[2])]=list(map(int,p[3:]))
 if p[0]=='TERM':
  _,i,d,n,b,a=p;assert(i,d,n)==('23','4','1')
  F[int(b)].append(int(a))
assert phase[4][:2]==[140143,1]
def add(B,x,y):
 while x:
  i=x.bit_length()-1
  if i not in B:B[i]=x,y;return True
  u,v=B[i];x^=u;y^=v
 return False
def solve(B,x):
 y=0
 while x:
  i=x.bit_length()-1
  if i not in B:return None
  u,v=B[i];x^=u;y^=v
 return y
def dy(a,b):
 return sum(a<<(20*i)for i in range(5) if b>>i&1)
Ids=[];B={}
for b,Y in sorted(F.items()):
 L={}
 for a in Y:
  if add(L,a,0):
   assert add(B,dy(a,b),1<<len(Ids))
   Ids.append((b,a))
assert len(Ids)==28
with open('FMM-A619-seven-native-rank156-packet-input.txt') as f:
 n=int(next(f));q,a,b,p,r,nt=map(int,next(f).split());assert q==23 and a==20 and b==18 and r==156
 T=[tuple(map(int,next(f).split()))for _ in range(nt)]
W=[0]*18
for u,v,w in T:
 for j in range(18):
  if w>>j&1:W[j]^=dy(u,v)
C=[0]*len(Ids)
for j,w in enumerate(W):
 v=solve(B,w)
 assert v is not None
 for q in range(len(Ids)):
  if v>>q&1:C[q]|=1<<j
D=defaultdict(list)
for (b,a),v in zip(Ids,C):D[b].append((a,v))
out={}
for b,P in D.items():
 d=rank([v for a,v in P]);out[b]=dict(coefficient_rank=d, products=P)
print('COMPRESSED COLOR RANKS', sorted((b,x['coefficient_rank'])for b,x in out.items()))
r=sum(x['coefficient_rank']for x in out.values())
print('TOTAL',r)
X=[0]*18
for (b,a),c in zip(Ids,C):
 for j in range(18):
  if c>>j&1:X[j]^=dy(a,b)
assert X==W
with open('FMM-A642-native-seven-far-unique-weighted-rank.json','x') as f:
 json.dump(dict(case=23, pair_space_dimension=len(B), weight=r, colors=out, target_slices=W),f,indent=2);f.write('\n')
