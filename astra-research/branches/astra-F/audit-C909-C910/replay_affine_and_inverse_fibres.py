#!/usr/bin/env python3
"""Independent affine-intercept, inverse-fibre ledger, and ordered masked output checks."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from random import Random
import json
P=Path(__file__).parent
class Field:
 def __init__(self,p,poly):
  self.p=p;self.d=len(poly);self.q=p**len(poly)
  def digits(x):return [x//p**i%p for i in range(len(poly))]
  def value(x):return sum(u*p**i for i,u in enumerate(x))
  D=[digits(x) for x in range(self.q)]
  self.plus=[[value((x+y)%p for x,y in zip(u,v)) for v in D] for u in D]
  self.neg=[value(-x%p for x in u) for u in D]
  self.times=[]
  for u in D:
   L=[]
   for v in D:
    s=[0]*(2*len(poly)-1)
    for i,x in enumerate(u):
     for j,y in enumerate(v):s[i+j]+=x*y
    for t in range(len(s)-1,len(poly)-1,-1):
     for i,x in enumerate(poly):s[t-len(poly)+i]-=x*s[t]
    L.append(value(x%p for x in s[:len(poly)]))
   self.times.append(L)
  assert all(len(set(L))==self.q for L in self.times[1:])
  self.inv=[0]+[L.index(1) for L in self.times[1:]]
 def a(self,x,y):return self.plus[x][y]
 def x(self,x,y):return self.times[x][y]
 def s(self,x,y):return self.a(x,self.neg[y])
 def pow(self,u,p):
  r=1
  while p:
   if p&1:r=self.x(r,u)
   u=self.x(u,u);p>>=1
  return r

def polynomials():
 # Independent expansion of C892's signed matching tape for the full affine
 # word set on F2 and width 3. Individual keys are (row label, column label,
 # row lane, column lane), not a desired output key.
 idx=list(product(range(2),repeat=2))
 word=[(b,a^b) for a,b in idx]
 tapes=[];bank=[]
 for i in range(4):
  L=Counter()
  fav=[{(j,l):1 for j in range(4) if j!=i and word[j][l]==word[i][l]}
       for l in range(2)]
  u={(i,2):1};v={(i,2):-1}
  for M in fav:u.update(M);v.update(M)
  for l,M in enumerate(fav):
   F={(i,l):1,**M}
   for (a,p),(b,q) in product(F,repeat=2):L[(a,b,p,q)]+=1
  for (a,p),s in u.items():
   for (b,q),t in v.items():L[a,b,p,q]-=s*t
  errors={}
  for (a,b,p,q),c in L.items():
   if a==b:assert c==int(a==i and p==q)
   elif c:assert c in (-1,1);errors[a,b,p,q]=c
  assert {(a,b,p,q) for (a,b,p,q),c in L.items() if a==b and c}=={(i,i,j,j) for j in range(3)}
  tapes.append((fav,u,v));bank.append(errors)
 return tapes,bank

def Madd(X,Y,s=1):return tuple(a+s*b for a,b in zip(X,Y))
def mm(x,y):return tuple(x[2*i]*y[j]+x[2*i+1]*y[2+j] for i,j in product(range(2),repeat=2))
def scale(L,J):return tuple(sum(s*J[a][p][k] for (a,p),s in L.items()) for k in range(4))

def case(F,V,typ,choose,t_lift,numeric):
 q=F.q;L=range(q);k=len(V)
 fibres=defaultdict(set)
 for a,x in product(L,repeat=2):fibres[typ(a,x)].add((a,x))
 assert len({len(V) for V in fibres.values()})==1
 output=set();pool=defaultdict(set);offsets=set();reused=Counter();seen_cross=set();on_mask=0;ord_fail=drop_fail=0
 R=random_data(q)
 tv,bank=polynomials() if numeric else (None,None)
 gates={}
 for t,g in fibres.items():
  sr,tr=choose(t)
  H={(F.x(sr,v),F.x(tr,v))for v in V}
  assert len(H)==k
  while g:
   a0,x0=min(g)
   qq=[(F.a(a0,a),F.a(x0,x)) for a,x in [(F.x(sr,v),F.x(tr,v))for v in V]]
   assert set(qq)<=g;g.difference_update(qq)
   assert all(typ(a,x)==t for a,x in qq)
   assert len({j[0]for j in qq})==len({j[1]for j in qq})==k
   for beta in L:
    RR=[];CC=[]
    for (a,x),v in zip(qq,V):
     b=F.s(beta,F.x(F.x(sr,x0),v));y=F.a(F.x(a,x),b)
     assert ((a,b),(x,y)) not in output
     output.add(((a,b),(x,y)));RR.append((a,b));CC.append((x,y))
    for i,j in product(range(k),repeat=2):
     if i==j:continue
     a,b=RR[i];x,y=CC[j]
     off=F.s(F.s(y,F.x(a,x)),b)
     diff=F.s(V[j],V[i]);assert off==t_lift(diff,V[j])
     tt=typ(a,x);pool[t].add(tt);offsets.add(off)
     key=(RR[i],CC[j]);seen_cross.add(key)
     on_mask+=off==0
    if numeric:
     assert k==4
     A0,B0=R
     A={i:A0[x]for i,x in enumerate(RR)};B={i:B0[x]for i,x in enumerate(CC)}
     for i,(fav,u,v) in enumerate(tv):
      w=mm(scale(u,A),scale(v,B));raw=tuple(-a for a in w)
      for l,Fv in enumerate(fav):
       Fv={(i,l):1,**Fv};raw=Madd(raw,mm(scale(Fv,A),scale(Fv,B)))
      corrected=rev=drop=raw
      for (a,b,p,r),s in bank[i].items():
       key=(RR[a],CC[b],p,r);literal=mm(A[a][p],B[b][r]);reused[key]+=1
       if key in gates:assert gates[key]==literal
       gates[key]=literal
       corrected=Madd(corrected,gates[key],-s);rev=Madd(rev,mm(B[b][r],A[a][p]),-s)
       aa,bb=key[0];xx,yy=key[1]
       if F.s(F.s(yy,F.x(aa,xx)),bb):drop=Madd(drop,gates[key],-s)
      want=(0,)*4
      for j in range(3):want=Madd(want,mm(A[i][j],B[i][j]))
      assert corrected==want;ord_fail+=rev!=want;drop_fail+=drop!=want
 assert output=={((a,b),(x,F.a(F.x(a,x),b))) for a,b,x in product(L,repeat=3)}
 count=Counter((typ(a,x),F.s(F.s(y,F.x(a,x)),b)) for a,b,x,y in product(L,repeat=4))
 ntypes=len({t for t,o in count});each=q**3//ntypes
 assert len(count)==ntypes*q and all(n==each for n in count.values())
 S=set.union(*pool.values())
 assert len(seen_cross)<=len(S)*len(offsets)*each
 return dict(Q=q,k=k,outputs=len(output),type_count=ntypes,type_offset_size=each,offset_count=len(offsets),
             distinct_physical_crosses=len(seen_cross),oriented_crosses_on_mask=on_mask,pool_types=len(S),
             distinct_bank_gates=len(gates),bank_uses=sum(reused.values()),rev_bad=ord_fail,
             fail_if_omit_mask_bank=drop_fail)
def random_data(q):
 r=Random(620909+q)
 return [{(a,b):[tuple(r.randint(-3,3)for _ in range(4))for _ in range(3)]for a,b in product(range(q),repeat=2)} for _ in range(2)]

F=Field(2,[1,1,0,0]);K=[x for x in range(16)if F.pow(x,4)==x]
f=lambda a:F.neg[F.pow(a,4)]
U=[x for x in range(1,16)if F.pow(x,5)==1]
C909=case(F,K,lambda a,x:F.s(x,f(a)),lambda t:(U[t%len(U)],f(U[t%len(U)])),
          lambda h,v:F.neg[F.x(h,v)],True)
def choose_inv(F,V,pi):
 A=[s for s in range(1,F.q)if all(pi(F.x(s,v))==pi(F.x(F.inv[s],v))for v in V)]
 # In this small identity fixture any such inverse pair works for partition.
 assert len(A)>1
 return lambda t:(A[t%len(A)],F.inv[A[t%len(A)]])
F=Field(2,[1,1,0]);pi=lambda a:a%2
V=[w for w in range(8) if not pi(F.x(F.s(2,F.inv[2]),w))];assert len(V)==4
C910_8=case(F,V,lambda a,x:pi(F.s(x,a)),choose_inv(F,V,pi),F.x,True)
F=Field(3,[1,0]);V=list(range(3));pi=lambda a:a%3
C910_9=case(F,V,lambda a,x:pi(F.s(x,a)),choose_inv(F,V,pi),F.x,False)
out={'C909_Q16':C909,'C910_Q8':C910_8,'C910_Q9':C910_9}
print(json.dumps(out,sort_keys=True))
(P/'replay_affine_and_inverse_fibres_result.json').write_text(json.dumps(out,indent=2)+'\n')
