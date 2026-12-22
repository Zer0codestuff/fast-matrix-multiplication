"""Standard-library exhaustive local identity and explicit finite-field schedules."""
from functools import lru_cache
from itertools import product
from collections import Counter
import json
from pathlib import Path
HERE=Path(__file__).parent

def idx(i,j):return 2*i+j
def expand(S):
 T=Counter()
 for A,B,C in S:
  for (i,u),(j,v),(k,w) in product(enumerate(A),enumerate(B),enumerate(C)):
   T[i,j,k]+=u*v*w
 return {k:v for k,v in T.items()if v}
def linear(A,P):return tuple(sum(a*b for a,b in zip(A,row,strict=True))for row in P)
def t1(V):return sum(u for e,u in V)
def small():
 T=json.loads((HERE/'C6-WIDTH2-INTEGER-LAURENT10.json').read_bytes())['terms'][:5]
 S=[]
 # Original local A=(a,b,c-a,d+b), B=(u,v,w+u,x+v), output (L,M,R-M).
 PA=((1,0,-1,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
 PB=((1,0,1,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
 PC=((1,0,0),(0,1,0),(0,-1,1))
 for U,V,W in T:
  X=[t1(U[a])for a in (0,1,2,3)];Y=[t1(V[b])for b in (2,3,4,5)];Z=[t1(W[c])for c in (1,2,3)]
  S.append((linear(X,PA),linear(Y,PB),linear(Z,PC)))
 F=[((0,1,0,0),(0,0,1,-1),(-1,0,0)),((1,-1,0,0),(0,0,1,0),(0,0,1))]
 W={(2*i+j,2*k+j,l):1 for l,(i,k)in enumerate(((0,0),(1,0),(1,1)))for j in range(2)}
 assert expand(S+F)==W
 assert all(x in (-1,0,1) for term in S+F for v in term for x in v)
 return S,F

# Fixed monic irreducibles over F3, ascending coefficients (plus leading 1).
F0={1:(0,),2:(1,0),3:(1,2,0),4:(2,1,0,0),5:(1,2,0,0,0),6:(2,1,0,0,0,0)}
def digits(x,n):
 return [(x//(3**j))%3 for j in range(n)]
class GF:
 def __init__(self,n):
  self.n=n;self.q=3**n;self.D=[digits(i,n)for i in range(self.q)]
  self.exp=[3**j for j in range(n)]; self.P=F0[n];self.one=1
  if n>1:
   for candidate in (self.P,*product(range(3),repeat=n)):
    if not candidate[0]:continue
    self.P=tuple(candidate);T=[-1]*self.q;j=1
    for k in range(self.q-1):
     if not j or T[j]!=-1:break
     T[j]=k;j=self.raw_multiply(j,3)
    else:
     if j==1:break
   else:raise RuntimeError('No primitive polynomial')
   self.power=[j for j,d in sorted(enumerate(T),key=lambda q:q[1])if j]
   self.logs=T
  self.minus=[self.enc([(-x)%3 for x in v])for v in self.D]
 def enc(self,U):return sum(k*v for k,v in zip(self.exp,U,strict=True))
 def add(self,x,y):return self.enc([(a+b)%3 for a,b in zip(self.D[x],self.D[y])])
 def neg(self,x):return self.minus[x]
 def sub(self,x,y):return self.add(x,self.neg(y))
 def raw_multiply(self,x,y):
  K=[0]*(2*self.n-1)
  for i,a in enumerate(self.D[x]):
   for j,b in enumerate(self.D[y]):K[i+j]+=a*b
  for i in range(len(K)-1,self.n-1,-1):
   for j,k in enumerate(self.P):K[i-self.n+j]-=K[i]*k
  return self.enc([u%3 for u in K[:self.n]])
 def mul(self,x,y):
  if not x or not y:return 0
  if self.n<=1:return x*y%3
  return self.power[(self.logs[x]+self.logs[y])%(self.q-1)]
 def inv(self,x):
  assert x
  if self.n<=1:return x
  return self.power[-self.logs[x]%(self.q-1)]
 def signray(self,x):return min(x,self.neg(x))

def triples(G,w,Avail):
 S={}
 for s in sorted(Avail):
  t=G.mul(w,G.inv(s));i=G.signray(t)
  r=G.signray(G.add(s,t))
  if s==i or i not in Avail or r not in Avail or r in (s,i):continue
  key=tuple(sorted((s,i)))
  if key in S:assert S[key][0]==r
  else:S[key]=(r,s,t)
 # Distinct r values follow from a quadratic root uniqueness proof.
 assert len({v[0]for v in S.values()})==len(S)
 node={u:e for e in S for u in e}
 assert len(node)==2*len(S)
 A={k:set()for k in S}
 for k,(w,s,t) in S.items():
  if w in node:A[k].add(node[w]);A[node[w]].add(k)
 # Find maximal independent set of this pseudoforest by leaf peeling and
 # an exact two-way choice on the final degree-two cycles.
 orig={u:set(v)for u,v in A.items()};picked=set()
 while A:
  leaf=next((k for k in A if len(A[k])<=1),None)
  if leaf is not None:
   picked.add(leaf);N={leaf,*A[leaf]}
   for n in N:
    for m in A[n]-N:A[m].discard(n)
   for n in N:del A[n]
   continue
  assert all(len(U)==2 for U in A.values()),A
  r=next(iter(A));L=[r];x=next(iter(A[r]))
  while x!=r:
   y=next(iter(A[x]-{L[-1]}));L.append(x);x=y
  picked.update(L[1::2])
  for e in L:del A[e]
 assert all(not(orig[u]&picked)for u in picked)
 return [[S[k][1],S[k][2],*k,S[k][0]]for k in sorted(picked)]

def plan(G,kmax):
 R={G.signray(i) for i in range(1,G.q)};plan=[]
 for j in range(kmax):
  P=max(((triples(G,w,R),w)for w in range(1,G.q)),key=lambda z:len(z[0]))
  L,w=P
  if len(L)<=1:break # No positive finite-instance gain would pay for this new correction bank.
  T=[u for s,t,a,b,c in L for u in (a,b,c)];assert len(T)==len(set(T)) and set(T)<=R
  R-=set(T);plan.append(dict(nu=w,triple_count=len(L),triples=L,remaining=len(R)))
  if not R:break
 return plan,R

def inspect(G,Plan,Left):
 q=G.q;n0=0;seen=set();tested=0
 checked_all=q<=81; bitmap=bytearray(q**3) if checked_all else None
 nkeys=set() if checked_all else None; ns=set()
 for Z in Plan:
  w=Z['nu'];assert w and w not in ns;ns.add(w)
  for s,t,k,l,r in Z['triples']:
   assert G.mul(s,t)==w and {k,l,r}=={G.signray(s),G.signray(t),G.signray(G.add(s,t))}
   assert not({k,l,r}&seen)
   seen|={k,l,r};n0+=1
   for a in range(q):
    for b in (range(q)if checked_all else (0,)):
     y0=G.add(G.add(G.mul(a,a),b),w)
     if checked_all:nkeys.add((a,b,a,y0))
     E=[]
     for s0 in (s,G.neg(s)):
      ca=G.add(a,s0);cb=G.sub(y0,G.mul(ca,a))
      x=G.sub(a,G.mul(w,G.inv(s0)));y=G.add(G.mul(a,x),b)
      assert y==G.add(G.mul(ca,x),cb)
      assert y0==G.add(G.mul(ca,a),cb)
      assert y0!=G.add(G.mul(a,a),b)
      tri=[(a,b,x,y),(ca,cb,x,y),(ca,cb,a,y0)]
      if checked_all:
       for la,lb,px,py in tri:
        h=(la*q+lb)*q+px
        assert bitmap[h]==0,('overlap',q,la,lb,px,py)
        bitmap[h]=1
      t=[G.signray(G.sub(x0,a0))for a0,b0,x0,y0 in tri]
      assert set(t)=={k,l,r}
      E.extend(tri)
     assert len(set(E))==6
     tested+=6
 assert len(seen)==3*n0 and not(seen&Left) and len(Left)+len(seen)==(q-1)//2
 C=n0*q*q
 if checked_all:
  assert len(nkeys)==len(Plan)*q*q
  real_coverage=0
  for la in range(q):
   flags=bytes(G.signray(G.sub(px,la)) in seen for px in range(q))
   for lb in range(q):
    h=(la*q+lb)*q
    assert bitmap[h:h+q]==flags,('incorrect complete union',q,la,lb)
   real_coverage+=q*sum(flags)
  assert sum(bitmap)==real_coverage==tested==6*C
 assert 6*C+(2*len(Left)+1)*q*q==q**3
 r=2*q**3-2*C+2*len(Plan)*q*q
 old=2*q**3-(q**3-q*q)//6
 return dict(q=q,covered_cycles=C,native_products=r,old_packed_products=old,classical_products=2*q**3,gain=old-r,
  checked_incidence_edges=tested,full_output_partition_replayed=checked_all,shared_nonedge_keys=len(Plan)*q*q,distinct_nonedge_key_slots=2,remaining_signed_types=len(Left))

def assembled_ring_check(G,Plan,S,F):
 # Deliberately noncommutative M_2(Z); multiplication is kept in A-before-B order.
 q=G.q
 def signed(coeff,V):
  return tuple(sum(c*v[j] for c,v in zip(coeff,V,strict=True)) for j in range(4))
 def mul(X,Y):
  return tuple(sum(X[2*i+k]*Y[2*k+j] for k in range(2))
               for i,j in product(range(2),repeat=2))
 def make(seed):
  import random
  rng=random.Random(seed)
  return [tuple(rng.randint(-6,6) for _ in range(4)) for i in range(2*q*q)]
 A,B=make(2519),make(4261)
 assert mul(A[0],B[0])!=mul(B[0],A[0])
 O={};corr={};nproducts=0
 for Z in Plan:
  w=Z['nu']
  for s,_,*rest in Z['triples']:
   for a,b in product(range(q),repeat=2):
    y0=G.add(G.add(G.mul(a,a),b),w)
    u=2*(a*q+b);y=2*(a*q+y0);ca={}
    if (a,b,w) not in corr:
     corr[a,b,w]=[mul(signed(U,(*A[u:u+2],(0,)*4,(0,)*4)),
                      signed(V,((0,)*4,(0,)*4,*B[y:y+2]))) for U,V,W in F]
     nproducts+=len(F)
    for s0 in (s,G.neg(s)):
     c=G.add(a,s0);z=G.sub(y0,G.mul(c,a))
     x=G.sub(a,G.mul(w,G.inv(s0)));yy=G.add(G.mul(a,x),b)
     v=2*(c*q+z);p=2*(x*q+yy)
     X=(*A[u:u+2],*A[v:v+2]);Y=(*B[p:p+2],*B[y:y+2])
     P=[mul(signed(U,X),signed(V,Y)) for U,V,W in S]+corr[a,b,w];nproducts+=len(S)
     for j,k in enumerate(((a,b,x),(c,z,x),(c,z,a))):
      assert k not in O;O[k]=signed([T[2][j] for T in S+F],P)
 for a,b,x in product(range(q),repeat=3):
  y=G.add(G.mul(a,x),b);u=2*(a*q+b);v=2*(x*q+y)
  E=signed((1,1),(mul(A[u],B[v]),mul(A[u+1],B[v+1])))
  if (a,b,x) in O:assert O[a,b,x]==E
  else:O[a,b,x]=E;nproducts+=2
 assert len(O)==q**3
 return nproducts

def run():
 import sys
 S,F=small();O=[]
 for n in map(int,sys.argv[1:] or [1,2,3,4,5]):
  G=GF(n);R,L=plan(G,12)
  Z=inspect(G,R,L)
  if G.q==27:
   assert assembled_ring_check(G,R,S,F)==Z['native_products']
   Z['assembled_noncommutative_outputs']=G.q**3
  print(Z,flush=True)
  O.append(dict(**Z,plan=R,uncovered=sorted(L)))
 (HERE/'SHARED-ERROR-C6-PACKING-EXACT.json').write_text(json.dumps(dict(width2=True,local_kernel=S,shared_corrections=F,local_coefficient_checks=48,fixtures=O),indent=2)+'\n')
if __name__=='__main__':run()
