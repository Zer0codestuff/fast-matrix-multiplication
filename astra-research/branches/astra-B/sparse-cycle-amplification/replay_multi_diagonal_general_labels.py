"""Small nonsquare-label replay for the margin/norm multi-diagonal extension."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
from replay_multi_diagonal import evaluate,exact_local,ngadd,ngneg
from replay_reciprocal_orbit import nmul
HERE=Path(__file__).parent
P0={(2,5):(1,0,1,0,0),(3,3):(1,2,0)}
class Field:
 def __init__(self,p,h):
  self.p=p;self.h=h;self.q=p**h;self.power=[p**j for j in range(h)]
  self.D=[tuple((v//t)%p for t in self.power)for v in range(self.q)]
  self.pol=P0[p,h];self.adds=[[self.enc([(u+v)%p for u,v in zip(A,B,strict=True)])for B in self.D]for A in self.D]
  self.negs=[self.enc([(-u)%p for u in A])for A in self.D]
  self.muls=[[self.raw(A,B)for B in self.D]for A in self.D]
  assert all(len(set(M))==self.q for M in self.muls[1:])
  self.invs=[0]+[M.index(1)for M in self.muls[1:]]
 def enc(self,V):return sum(u*v for u,v in zip(self.power,V,strict=True))
 def raw(self,U,V):
  w=[0]*(2*self.h-1)
  for i,a in enumerate(U):
   for j,b in enumerate(V):w[i+j]+=a*b
  for i in range(len(w)-1,self.h-1,-1):
   for j,c in enumerate(self.pol):w[i+self.h*-1+j]-=w[i]*c
  return self.enc([u%self.p for u in w[:self.h]])
 def add(self,a,b):return self.adds[a][b]
 def sub(self,a,b):return self.add(a,self.negs[b])
 def mul(self,a,b):return self.muls[a][b]
def replay(p,h,d):
 G=Field(p,h);q=G.q;f=[G.enc(V[::-1])for V in G.D];t=G.add(p,G.invs[p])
 pw=[1]
 for _ in range(d-1):pw.append(G.mul(t,pw[-1]))
 V=[]
 for co in product(range(p),repeat=d):
  r=0
  for a,b in zip(co,pw,strict=True):r=G.add(r,G.mul(a,b))
  V.append(r)
 k=p**d;assert len(set(V))==k
 U=[s for s in range(1,q)if not any(G.D[s][:d-1]) and not any(G.D[s][h-d+1:])]
 assert len(U)==p**(h-2*(d-1))-1
 for s,v in product(U,V):assert f[G.mul(s,v)]==G.mul(f[s],v)
 C=Counter(G.mul(s,f[s]) for s in U);D0=max(C,key=C.get);assert D0
 U1=[s for s in U if G.mul(s,f[s])==D0 and s<=G.negs[s]]
 cand={t:[{G.add(t,G.mul(f[s],v))for v in V if v}for s in U1]for t in range(q)}
 assert all(len(set.union(*cs))==(k-1)*len(cs)for cs in cand.values())
 S=set(range(q))
 for x in range(q):
  S.remove(x)
  if not all(any(A<=S for A in cs)for cs in cand.values()):S.add(x)
 off={G.mul(D0,G.mul(G.sub(b,a),b))for a,b in product(V,repeat=2)if a!=b}
 import random
 R=random.Random(631)
 A,B=[[tuple(tuple(R.randint(-4,4)for _ in range(4))for t in range(2))
        for _ in range(q*q)]for t in range(2)]
 native={};cache={};batches=0
 for t,cs in cand.items():
  s=next(s for s,A in zip(U1,cs,strict=True)if A<=S)
  used=set()
  for a0 in range(q):
   if a0 in used:continue
   a=[G.add(a0,G.mul(s,v))for v in V];used.update(a)
   x=[G.add(f[u],t)for u in a]
   x0=G.add(f[a0],t)
   for b0 in range(q):
    b=[G.sub(b0,G.mul(G.mul(s,x0),v)) for v in V]
    y=[G.add(G.mul(u,v),w)for u,v,w in zip(a,x,b,strict=True)]
    H=[(u*q+v,w*q+z)for u,v,w,z in zip(a,b,x,y,strict=True)];batches+=1
    assert len({u for u,v in H})==len({v for u,v in H})==k
    for i,j in product(range(k),repeat=2):
     if i!=j:
      f0=G.sub(x[j],f[a[i]]);d0=G.sub(G.sub(y[j],G.mul(a[i],x[j])),b[i])
      assert f0 in S and d0==G.mul(D0,G.mul(G.sub(V[j],V[i]),V[j])) and d0 in off
    for (i,j),val in zip(H,evaluate(nmul,A,B,cache,H),strict=True):
     assert (i,j)not in native;native[i,j]=val
     assert val==ngadd(nmul(A[i][0],B[j][0]),nmul(A[i][1],B[j][1]))
   assert len(set.intersection(used,set(range(q))))==len(used)
  assert len(used)==q
 assert len(native)==q**3 and len(cache)<=q*q*len(S)*len(off)
 return dict(p=p,h=h,d=d,local_ordered_coefficient_checks=exact_local(k),q=q,k=k,
  norm_fiber_size=C[D0],noncommutative_outputs=len(native),batches=batches,
  bank_types=len(S),offsets=len(off),correction_banks=len(cache),products=(k+1)*batches+2*len(cache))
def main():
 O=[replay(*t)for t in ((2,5,2),(3,3,2))]
 for z in O:print(z,flush=True)
 (HERE/'MULTI-DIAGONAL-ALL-LABEL-DEGREES-EXACT-REPLAY.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
