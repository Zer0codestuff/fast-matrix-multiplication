#!/usr/bin/env python3
"""Independent disjoint helpers, ordered relative bank and dense exact replay of C899 §§1–2."""
import json
from itertools import product
from random import Random
from pathlib import Path
class Field:
 def __init__(self,l,poly):
  self.q=1<<l
  def raw(x,y):
   out=0
   while y:
    if y&1:out^=x
    x<<=1;y>>=1
    if x&self.q:x^=poly
   return out
  self.M=[[raw(x,y) for y in range(self.q)] for x in range(self.q)]
  self.I=[0]+[self.M[x].index(1) for x in range(1,self.q)]
  assert all(len(set(A))==self.q for A in self.M[1:])
 def pow(self,x,e):
  if e<0:x=self.I[x];e=-e
  a=1
  while e:
   if e&1:a=self.M[a][x]
   x=self.M[x][x];e>>=1
  return a
 def solve(self,W,target=None):
  T=[list(r)+([] if target is None else [x]) for r,x in zip(W,target if target is not None else [None]*len(W))]
  n=len(W[0]) if W else 0;r=0
  for c in range(n):
   i=next((k for k in range(r,len(T)) if T[k][c]),None)
   if i is None:continue
   T[i],T[r]=T[r],T[i]
   T[r]=[self.M[self.I[T[r][c]]][x] for x in T[r]]
   for k in range(len(T)):
    if k==r:continue
    a=T[k][c]
    if a:T[k]=[x^self.M[a][u] for x,u in zip(T[k],T[r])]
   r+=1
  return r if target is None else [row[-1] for row in T]
 def lin(self,weights,terms):
  a=(0,)*4
  for s,x in zip(weights,terms):
   if s:a=tuple(i^self.M[s][j] for i,j in zip(a,x))
  return a
 def add(self,*values):return tuple(xor(z) for z in zip(*values)) if values else (0,)*4
 def mm(self,x,y):
  M=self.M
  return (M[x[0]][y[0]]^M[x[1]][y[2]], M[x[0]][y[1]]^M[x[1]][y[3]],
          M[x[2]][y[0]]^M[x[3]][y[2]], M[x[2]][y[1]]^M[x[3]][y[3]])
def xor(xs):
 from functools import reduce
 from operator import xor
 return reduce(xor,xs,0)
def submasks(e):
 while True:
  yield e
  if not e:return
  e=(e-1)&submasks.ind
def shadow(q,w,s):
 D={0}
 for p,r in product(range(w),repeat=2):
  if p==r:continue
  e=((p-r)*s)%(q-1);assert e
  submasks.ind=e; D.update(submasks(e))
 return sorted(D)
def tapes(F,w,s):
 q=F.q;D=shadow(q,w,s);d=len(D); assert 2*d<=q
 E=[[F.pow(x,e) for e in D] for x in range(q)]
 def greedy(U):
  S=[]
  for x in U:
   if F.solve([E[z] for z in S+[x]])>len(S):S.append(x)
  return S
 rng=Random(620899+q)
 for _ in range(500):
  u=list(range(q));rng.shuffle(u)
  S=greedy(u);T=greedy([x for x in u if x not in S])
  assert len(S)==d
  if len(T)==d:break
 else:raise AssertionError
 assert not set(S)&set(T)
 def powers(x,negative=False):
  return tuple(F.pow(x,(-1 if negative else 1)*p*s) for p in range(w)) if x else (0,)*w
 def rt(U,H):
  P=sorted(set(U+H));Z=[[E[h][i] for h in H] for i in range(d)]
  W={}
  for i in U:
   weights=F.solve(Z,E[i])
   L={i:1,**dict(zip(H,weights))}
   W[i]=L
   for j in U:
    for p,r in product(range(w),repeat=2):
     v=xor(F.M[coef][F.M[powers(e^j)[p]][powers(e^j,True)[r]]] for e,coef in L.items())
     assert v==int(i==j and p==r)
  return (U,P,W)
 U=list(sorted(set(range(q))-set(S)))
 return powers,(rt(U,S),rt(S,T)),(S,T),d
def dense(F,w,Tape,basis,powers):
 q=F.q;L=max(x.bit_length() for x in basis);n=1<<L
 rng=Random(899000)
 code=[xor(row for i,row in enumerate(basis) if u>>i&1) for u in range(q)]
 assert len(set(code))==q
 # A code label is the additive coordinate vector's binary mask, so iota is this identification.
 bad={v for v in range(n) if any(c&v==0 for c in code[1:])}
 A={(x,p):tuple(rng.randrange(q) for _ in range(4)) for x in range(n) for p in range(w)}
 B={(x,p):tuple(rng.randrange(q) for _ in range(4)) for x in range(n) for p in range(w)}
 seen=set();cache={};hist=defaultdict(set);dropped_u={};dropped_c={};wrong_u=wrong_c=0;badorder=0;uses=0
 for t in range(n):
  if t in bad:
   for x in range(n):assert (x,x^t) not in seen;seen.add((x,x^t))
   continue
  H={t&c for c in code};assert len(H)==q
  left=set(range(n))
  while left:
   # Change coset representatives as well as differences, to stress translation.
   a0=rng.choice(tuple(sorted(left)))
   rows=[a0^(t&c) for c in code]
   left.difference_update(rows)
   cols=[a^t for a in rows]
   for band,(U,P,Coeff) in enumerate(Tape):
    raw={};err={};reversed_err={}
    for e in P:
     AV={i:F.lin(powers(e^i),[A[rows[i],l] for l in range(w)]) for i in U}
     BV={j:F.lin(powers(e^j,True),[B[cols[j],l] for l in range(w)]) for j in U}
     raw[e]=F.mm(F.add(*AV.values()),F.add(*BV.values()))
     es=[];rs=[]
     for i in U:
      for j in U:
       if i==j:continue
       x,y=rows[i],cols[j];codeword=code[i^j];v=x^y; u=e^i
       assert v==(t^(t&codeword)) and not v&codeword
       form=(powers(e^i),powers(e^j,True))
       assert form==(powers(u),powers(u^code.index(codeword),True))
       K=(x,y,codeword,u)
       value=F.mm(AV[i],BV[j]);rx=F.mm(BV[j],AV[i])
       if K in cache:assert cache[K]==(form,value)
       cache[K]=(form,value);hist[K].add((t,band));uses+=1
       for key,dic,pos in ((K[:3],dropped_u,0),((x,y,u),dropped_c,1)):
        prior=dic.setdefault(key,form)
        if prior!=form:
         if pos==0:wrong_u+=1
         else:wrong_c+=1
       es.append(value);rs.append(rx)
     err[e]=F.add(*es);reversed_err[e]=F.add(*rs)
    for i,W in Coeff.items():
     x,y=rows[i],cols[i]
     assert (x,y) not in seen;seen.add((x,y))
     f=lambda Q:F.lin(W.values(),[Q[e] for e in W])
     own=F.add(*(F.mm(A[x,l],B[y,l]) for l in range(w)))
     assert F.add(f(raw),f(err))==own
     badorder+=F.add(f(raw),f(reversed_err))!=own
 assert len(seen)==n*n
 upper=q*n*sum(1<<(L-c.bit_count()) for c in code[1:])
 assert len(cache)<=upper
 return dict(outputs=len(seen),bad_differences=len(bad),physical_keys=len(cache),bank_upper=upper,bank_uses=uses,
             different_differences=sum(len({t for t,b in h})>1 for h in hist.values()),
             different_tape_bands=sum(len({b for t,b in h})>1 for h in hist.values()),
             conflicts_if_missing_u=wrong_u,conflicts_if_missing_c=wrong_c,noncommuting_fail_if_swapped=badorder)
from collections import defaultdict
F=Field(4,0x13);pw,T,helper,D=tapes(F,2,3)
out={'q16':{'helpers':helper,'D':D,'private_gates':sum(len(z[1]) for z in T),
            'dense':dense(F,2,T,[19,34,52,24],pw)}}
F=Field(5,0x25);pw,T,helper,D=tapes(F,3,3)
out['q32']={'helpers':helper,'D':D,'private_gates':sum(len(z[1]) for z in T)}
Path(__file__).with_name('replay_relative_bank_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,sort_keys=True))
