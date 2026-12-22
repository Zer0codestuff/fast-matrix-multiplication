#!/usr/bin/env python3
"""Independent finite-set exact checks of D725's collinear parity/reservoir macros."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
P=Path(__file__).parent
Z=(F(0),F(0),F(0))
def s(x):return (F(x),F(0),F(0))
def tag(x):return (F(0),F(x),F(0))
def bank(i):return (F(0),F(0),F(i))
def plus(*A):return tuple(map(sum,zip(*A))) if A else Z
def neg(A):return tuple(-x for x in A)
def canon(a):
 X=[x for h in a for x in (h,neg(h))]
 assert len(X)==len(set(X)) and Z not in X
 return set(X)
class Tape:
 def __init__(self,C,r):
  self.C={s(x) for x in C}|canon(bank(i) for i in range(1,r+1));self.r=r
  self.moves=0; self.omitted=0; self.zero_pair_moves=0
 def move(self,a,b):
  rem,ins=set(a),set(b)
  assert len(rem)==len(ins)==2 and Z not in ins and rem<=self.C
  assert plus(*a)==plus(*b)
  if rem==ins:self.omitted+=1;return
  assert not rem&ins # otherwise the equal sum would have been a whole no-op.
  assert not (self.C-rem)&ins
  self.C=(self.C-rem)|ins;self.moves+=1
  if plus(*a)==Z:self.zero_pair_moves+=1
 def vals(self):
  return {x for x,z,w in self.C if not z and not w}
 def choose(self,f):
  for i in range(1,1000):
   t=F(i*i+1,2*i+1)
   if f(t):return t
  raise AssertionError
 def split(self,U,a,b,c): 
  assert U==a+b+c and self.r>0
  b0=bank(self.r)
  eta=self.choose(lambda t:tag(t) not in self.C and neg(tag(t)) not in self.C)
  D=tag(eta)
  self.move((b0,neg(b0)),(D,neg(D)));self.r-=1
  v=plus(s(b+c),D)
  self.move((s(U),D),(s(a),v))
  self.move((v,neg(D)),(s(b),s(c)))
 def contract(self,a,b,c):
  U=a+b+c;assert U
  eta=self.choose(lambda t:plus(s(b+c),tag(t)) not in self.C and neg(tag(t)) not in self.C)
  D=tag(eta);v=plus(s(b+c),D)
  self.move((s(b),s(c)),(v,neg(D)))
  self.move((s(a),v),(s(U),D))
  self.r+=1;b0=bank(self.r)
  self.move((D,neg(D)),(b0,neg(b0)))
 def pair(self,a,b,x,y):
  self.move((s(a),s(b)),(s(x),s(y)))
 def normalize(self,target):
  cur=sorted(self.vals())
  assert len(cur)==len(target) and sum(cur)==sum(target)
  if len(cur)==1:return
  if len(cur)==2:self.pair(*cur,*target);return
  a,b,c=cur;x,y,z=target;S=a+b+c
  def good(t):
   u=a+b-t;v=S-t-x
   return len({t,u,c})==3 and len({t,x,v})==3 and 0 not in (t,u,v) and t not in (a,b,x,y,z)
  t=self.choose(good);u=a+b-t;v=S-t-x
  self.pair(a,b,t,u);self.pair(u,c,x,v);self.pair(t,v,y,z)
 def reduce(self):
  q=len(self.vals());S=sum(self.vals())
  k=2 if q%2==0 else (1 if S else 3)
  while len(self.vals())>k:
   C=sorted(self.vals());a,b,c=C[:3]
   if len(C)>3:
    d=C[3];R=set(C)-{a,d};survive=set(C)-{a,b,c,d}
    def good(x):
     y=a+d-x;z=x+b+c
     return x!=y and x not in R|{0} and y not in R|{0} and z not in survive|{0,y}
    x=self.choose(good);y=a+d-x
    self.pair(a,d,x,y);a=x
   assert a+b+c
   self.contract(a,b,c)
  if k==1:T=(S,)
  elif k==2:
   t=self.choose(lambda x:x!=S-x and S-x!=0);T=(t,S-t)
  else:T=(F(1),F(2),F(-3))
  self.normalize(T)
  assert self.vals()==set(T)
  return self.moves,self.omitted,self.zero_pair_moves
def check_round(a,b,c):
 U=a+b+c; T=Tape([U],3);start=set(T.C)
 T.split(U,a,b,c);assert T.vals()=={a,b,c}
 T.contract(a,b,c);assert T.C==start
 return T.moves,T.omitted,T.zero_pair_moves

vals=list(map(F,[-4,-3,-2,-1,1,2,3,4]))
rounds=zero=0; count=[0,0,0];reductions=0;zero_triples=0
for L in combinations(vals,3):
 a,b,c=L
 if a+b+c:
  for t in (L,(c,a,b),(b,c,a)):
   for i,x in enumerate(check_round(*t)):count[i]+=x
   rounds+=1
for d in range(2,8):
 for L in combinations(vals,d):
  T=Tape(L,3);N=len(T.C)
  if sum(L)==0:zero+=1
  if d==3 and sum(L)==0:zero_triples+=1
  for i,x in enumerate(T.reduce()):count[i]+=x
  assert len(T.C)==N
  reductions+=1
assert count[1]>0 and zero_triples>0
R=dict(roundtrip_orders=rounds,bank_reductions=reductions,zero_sum_banks=zero,zero_sum_triples=zero_triples,
       nontrivial_moves=count[0],omitted_noops=count[1],opposite_pair_relabels=count[2])
print(json.dumps(R,sort_keys=True))
(P/'replay_zero_sum_reservoir_result.json').write_text(json.dumps(R,indent=2)+'\n')
