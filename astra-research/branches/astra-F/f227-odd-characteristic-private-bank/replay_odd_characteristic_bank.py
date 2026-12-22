#!/usr/bin/env python3
"""Odd-characteristic digit shadow, two helpers, and exact ordered bank."""
from itertools import product
from pathlib import Path
from collections import defaultdict
from random import Random
import json
P=Path(__file__).parent
def digits(x,p,l):return [(x//p**j)%p for j in range(l)]
def pack(V,p):return sum(x*p**j for j,x in enumerate(V))
class Fq:
 def __init__(self,p,poly):
  self.p=p;self.l=len(poly);self.q=p**len(poly)
  D=[digits(x,p,self.l) for x in range(self.q)]
  self.D=D;self.Plus=[[pack(((a+b)%p for a,b in zip(x,y)),p) for y in D] for x in D]
  self.Neg=[pack(((-a)%p for a in x),p) for x in D]
  self.Mul=[]
  for x in D:
   M=[]
   for y in D:
    z=[0]*(2*self.l-1)
    for i,a in enumerate(x):
     for j,b in enumerate(y):z[i+j]+=a*b
    for i in reversed(range(self.l,len(z))):
     for j,t in enumerate(poly):z[i-self.l+j]-=z[i]*t
    M.append(pack((v%p for v in z[:self.l]),p))
   self.Mul.append(M)
  assert all(len(set(M))==self.q for M in self.Mul[1:])
  self.inv=[0]+[M.index(1) for M in self.Mul[1:]]
 def a(self,x,y):return self.Plus[x][y]
 def s(self,x,y):return self.Plus[x][self.Neg[y]]
 def m(self,x,y):return self.Mul[x][y]
 def pow(self,x,e):
  if e<0:x=self.inv[x];e=-e
  a=1
  while e:
   if e&1:a=self.m(a,x)
   x=self.m(x,x);e>>=1
  return a
 def solve(self,W,rhs=None):
  T=[list(R)+([] if rhs is None else [rhs[i]]) for i,R in enumerate(W)]
  a=0
  for c in range(len(W[0])):
   z=next((i for i in range(a,len(T)) if T[i][c]),None)
   if z is None:continue
   T[z],T[a]=T[a],T[z];T[a]=[self.m(x,self.inv[T[a][c]]) for x in T[a]]
   for i in range(len(T)):
    if i!=a and T[i][c]:T[i]=[self.s(x,self.m(T[i][c],y)) for x,y in zip(T[i],T[a])]
   a+=1
  return a if rhs is None else [r[-1] for r in T]
 def sum(self,M):
  out=0
  for x in M:out=self.a(out,x)
  return out
 def vadd(self,M):
  X=(0,)*4
  for y in M:X=tuple(self.a(a,b) for a,b in zip(X,y))
  return X
 def vsub(self,X,Y):return tuple(self.s(x,y) for x,y in zip(X,Y))
 def lin(self,c,X):return self.vadd(tuple(self.m(k,y) for y in x) for k,x in zip(c,X))
 def mm(self,X,Y):
  return tuple(self.a(self.m(X[2*i],Y[j]),self.m(X[2*i+1],Y[2+j])) for i,j in product(range(2),repeat=2))
 def coord(self,x,y):return pack((a*b%self.p for a,b in zip(self.D[x],self.D[y])),self.p)
def shadow(F,w,s):
 D={0}
 for i,j in product(range(w),repeat=2):
  if i==j:continue
  t=(i-j)*s%(F.q-1); assert t
  D.update(pack(e,F.p) for e in product(*(range(v+1) for v in F.D[t])))
 return sorted(D)
def private(F,w,s):
 q=F.q;D=shadow(F,w,s);d=len(D);assert 2*d<=q
 E=[[F.pow(x,e) for e in D] for x in range(q)]
 def greedy(U):
  S=[]
  for t in U:
   if F.solve([E[u] for u in S+[t]])>len(S):S.append(t)
  return S
 rng=Random(620227)
 for _ in range(500):
  u=list(range(q));rng.shuffle(u)
  S=greedy(u);T=greedy([x for x in u if x not in S])
  assert len(S)==d
  if len(T)==d:break
 else:raise AssertionError
 def powers(v,sgn=1):return tuple(F.pow(v,sgn*i*s) if v else 0 for i in range(w))
 def route(U,H):
  P=sorted(set(U+H));L=[[E[h][i] for h in H] for i in range(d)]; W={}
  for i in U:
   c=F.solve(L,E[i]); W[i]={i:F.Neg[1],**dict(zip(H,c))}
   for j in U:
    for r,s in product(range(w),repeat=2):
     assert F.sum(F.m(coef,F.m(powers(F.s(e,j))[r],powers(F.s(e,j),-1)[s]))
                  for e,coef in W[i].items())==int(i==j and r==s)
  return U,P,W
 return powers,(route(sorted(set(range(q))-set(S)),S),route(S,T)),(S,T),d
def dense(F,w,private):
 q=F.q;pw,T,helper,D=private
 # Deliberately use the full p-ary code on l block coordinates. This is a finite
 # identity check, not a scout competitive with low-rate asymptotic parameters.
 X=range(q);good=[t for t in X if all(F.D[t])]
 B=[t for t in X if t not in good]
 rng=Random(898227)
 A={(x,k):tuple(rng.randrange(q) for _ in range(4)) for x in X for k in range(w)}
 C={(x,k):tuple(rng.randrange(q) for _ in range(4)) for x in X for k in range(w)}
 seen=set();cache={};hist=defaultdict(set);uses=0;badorder=0
 for t in B:
  for x in X:seen.add((x,F.a(x,t)))
 for t in good:
  a0=rng.randrange(q);rows=[F.a(a0,F.coord(t,i)) for i in X];cols=[F.a(x,t) for x in rows]
  assert len(set(rows))==len(set(cols))==q
  for band,(U,P,W) in enumerate(T):
   R={};H={};Hr={}
   for e in P:
    av={i:F.lin(pw(F.s(e,i)),[A[rows[i],p] for p in range(w)]) for i in U}
    bv={j:F.lin(pw(F.s(e,j),-1),[C[cols[j],p] for p in range(w)]) for j in U}
    R[e]=F.mm(F.vadd(av.values()),F.vadd(bv.values()));h=[];hr=[]
    for i in U:
     for j in U:
      if i==j:continue
      c=F.s(j,i);x,y=rows[i],cols[j];v=F.s(y,x);u=F.s(e,i)
      assert v==F.a(t,F.coord(t,c))
      assert all(a!=F.p-1 or not b for a,b in zip(F.D[c],F.D[v]))
      f=(pw(F.s(e,i)),pw(F.s(e,j),-1))
      assert f==(pw(u),pw(F.s(u,c),-1))
      g=(x,y,c,u);val=F.mm(av[i],bv[j]);hist[g].add((t,band));uses+=1
      if g in cache:assert cache[g]==(f,val)
      cache[g]=(f,val);h.append(val);hr.append(F.mm(bv[j],av[i]))
    H[e]=F.vadd(h);Hr[e]=F.vadd(hr)
   for i,K in W.items():
    x,y=rows[i],cols[i]
    assert (x,y) not in seen;seen.add((x,y))
    use=lambda Q:F.lin(K.values(),[Q[e] for e in K])
    expected=F.vadd(F.mm(A[x,p],C[y,p]) for p in range(w))
    assert F.vsub(use(R),use(H))==expected
    badorder+=F.vsub(use(R),use(Hr))!=expected
 assert len(seen)==q*q
 upper=q*q*sum(F.p**(F.l-sum(x==F.p-1 for x in F.D[c])) for c in range(1,q))
 assert len(cache)<=upper
 return dict(size=q,good=len(good),bad=len(B),ordered_good_outputs=q*len(good),all_positions=len(seen),keys=len(cache),uses=uses,upper=upper,
             reused_differences=sum(len({t for t,b in h})>1 for h in hist.values()),
             reused_bands=sum(len({b for t,b in h})>1 for h in hist.values()),
             reverse_rejected=badorder,helper_bases=helper,shadow=D)
F=Fq(3,[2,2,0]);T=private(F,2,2)
R={'p3_q27':dense(F,2,T)}
G=Fq(3,[2,1,0,0]); powers,T,H,D=private(G,3,8)
R['p3_q81']=dict(helper_bases=H,shadow=D,private_gates=sum(len(t[1]) for t in T))
(P/'replay_odd_characteristic_bank_result.json').write_text(json.dumps(R,indent=2)+'\n')
print(json.dumps(R,sort_keys=True))
