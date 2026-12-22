"""Finite dense block descents of a whole rich-field relative-bank circuit."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import json

HERE=Path(__file__).parent

class BinaryField:
 def __init__(self,n,modulus):
  self.n=n;self.q=1<<n;self.mod=modulus
  assert modulus>>n==1
  order=self.q-1
  fac=[];e=order;p=2
  while p*p<=e:
   if not e%p:
    fac.append(p)
    while not e%p:e//=p
   p+=1
  if e>1:fac.append(e)
  # Existence of an element of exact order 2^n-1 certifies that all
  # nonzero elements of this n-dimensional quotient are units.
  self.generator=next(g for g in range(2,self.q)
       if self.pow(g,order)==1 and all(self.pow(g,order//p)!=1 for p in fac))
 def mul(self,a,b):
  v=0
  while b:
   if b&1:v^=a
   b>>=1;a<<=1
   if a>>self.n:a^=self.mod
  return v
 def school(self,a,b):
  # Explicit separated coefficient tensor via monomial multiplication.
  v=0
  for i,j in product(range(self.n),repeat=2):
   if (a>>i)&(b>>j)&1:v^=1<<(i+j)
  while v>>self.n:v^=self.mod<<(v.bit_length()-1-self.n)
  return v
 def pow(self,a,b):
  v=1
  while b:
   if b&1:v=self.mul(v,a)
   a=self.mul(a,a);b>>=1
  return v

def gauss(V,F,invert=False):
 d=len(V[0]);Q=[v.copy()for v in V];piv=[];pos=0
 for j in range(len(V[0])if not invert else len(V)):
  i=next((k for k in range(pos,len(Q))if Q[k][j]),None)
  if i is None:continue
  Q[i],Q[pos]=Q[pos],Q[i];piv.append(j)
  q=F.pow(Q[pos][j],F.q-2)
  Q[pos]=[F.mul(x,q)for x in Q[pos]]
  for k in range(len(Q)):
   if k==pos or not Q[k][j]:continue
   a=Q[k][j];Q[k]=[x^F.mul(y,a)for x,y in zip(Q[k],Q[pos],strict=True)]
  pos+=1
  if pos==len(Q):break
 return Q,piv
def dot(F,X,Y):
 z=0
 for x,y in zip(X,Y,strict=True):z^=F.mul(x,y)
 return z

def helper_plan(F):
 q=16;stride=3;D=sorted({n for m in (3,12)for n in range(q)if n&m==n})
 V=[[F.pow(z,j)for j in D]for z in range(q)];d=len(D)
 def rank(S):
  return len(gauss([V[s]for s in S],F)[1])
 for H0 in combinations(range(q),d):
  if rank(H0)!=d:continue
  R=[z for z in range(q)if z not in H0]
  H1=next((H1 for H1 in combinations(R,d)if rank(H1)==d),None)
  if H1 is not None:break
 else:raise AssertionError
 def tape(G,T,H):
  A=[V[s]+[int(i==j)for j in range(d)]for i,s in enumerate(H)]
  Q,piv=gauss(A,F,True);assert len(piv)==d
  Inv=[v[d:]for v in Q]
  W={}
  for o in T:
   W[o]={o:1}
   W[o].update({s:dot(F,V[o],[Inv[i][j]for i in range(d)])for j,s in enumerate(H)})
   assert all(dot(F,W[o].values(),[V[t][j]for t in W[o]])==0 for j in range(d))
  return G,T,W
 return [tape(list(range(q)),R,H0),tape(list(H0)+list(H1),H0,H1)]

def c899_small(A,B,F,mul):
 # A/B entries are in a field E containing this F16; rich scalar mappers
 # are supplied by mul. Both q-gate stages have exact helper routing.
 e=F.n;q=16;N=32
 E16=BinaryField(4,0b10011);T=helper_plan(E16)
 z=F.pow(F.generator,(F.q-1)//15)
 a=next(F.pow(z,i)for i in range(1,15) if
        F.pow(F.pow(z,i),4)^F.pow(z,i)^1==0)
 embed={}
 for u in range(16):
  v=0
  for j in range(4):
   if u>>j&1:v^=F.pow(a,j)
  embed[u]=v
 assert len(set(embed.values()))==16
 assert all(embed[E16.mul(u,v)]==F.mul(embed[u],embed[v])for u,v in product(range(16),repeat=2))
 C=[u|((u.bit_count()&1)<<4)for u in range(q)]
 S={t for t in range(N)if any(not(t&c)for c in C[1:])}
 bank={};out={};nb=0;ng=0
 def fac(u):
  if not u:return ((0,0),(0,0))
  return ((1,embed[E16.pow(u,3)]),(1,embed[E16.pow(u,12)]))
 for t in range(N):
  if t in S:
   for x in range(N):
    y=x^t;out[x,y]=mul(A[x][0],B[y][0])^mul(A[x][1],B[y][1]);nb+=2
   continue
  H=[t&c for c in C];assert len(set(H))==q
  used=set()
  for c0 in range(N):
   if c0 in used:continue
   RR=[c0^x for x in H];CC=[x^t for x in RR];used.update(RR)
   for G,V,W in T:
    even={}
    for v in G:
     aa={i:dot(F,fac(v^i)[0],A[RR[i]])for i in V}
     bb={i:dot(F,fac(v^i)[1],B[CC[i]])for i in V}
     a=b=0
     for i in V:a^=aa[i];b^=bb[i]
     z=mul(a,b);ng+=1
     for i,j in product(V,repeat=2):
      if i==j:continue
      c=C[i^j];x,y=RR[i],CC[j];u=v^i
      assert not(c&(x^y)) and fac(u^i^j)[1]==fac(v^j)[1]
      key=(x,y,c,u)
      if key not in bank:bank[key]=mul(aa[i],bb[j])
      z^=bank[key]
     even[v]=z
    for i in V:
     assert (RR[i],CC[i])not in out
     out[RR[i],CC[i]]=dot(F,[embed[c]for c in W[i].values()],[even[v]for v in W[i]])
  assert len(used)==N
 assert len(out)==N*N
 return out,dict(bad_types=len(S),private_gates=ng,bank_gates=len(bank),bad_gates=nb)

def run(b,N,e,mod):
 M=32;w=2;E=BinaryField(e,mod)
 assert e%4==0 and e>=b*b and N<=M*b
 R=Random(N);A=[[R.randrange(2) if i<N else 0 for k in range(w)]for i in range(b*M)]
 B=[[R.randrange(2) if j<N else 0 for j in range(b*M)]for k in range(w)]
 AA=[tuple(sum(A[M*i+r][k]<<i for i in range(b))for k in range(w))for r in range(M)]
 BB=[tuple(sum(B[k][M*j+s]<<(b*j) for j in range(b))for k in range(w))for s in range(M)]
 # The schoolbook bilinear extension tape is checked against an independent
 # shift/reduce multiplier on all actual data products in this fixture.
 def mul(a,b):
  x=E.school(a,b)
  assert x==E.mul(a,b)
  return x
 out,L=c899_small(AA,BB,E,mul)
 for r,s in product(range(M),repeat=2):
  word=out[r,s]
  assert word>>(b*b)==0
  for i,j in product(range(b),repeat=2):
   u,v=M*i+r,M*j+s
   want=(A[u][0]&B[0][v])^(A[u][1]&B[1][v])
   assert (word>>(i+b*j)&1)==want
 return dict(b=b,N=N,M=M,extension=e,subfield=4,outputs_checked=(M*b)**2,actual_nsquare=N*N,**L)

def main():
 U=[run(2,61,4,0b10011),run(3,95,12,0x1053)]
 for z in U:print(z,flush=True)
 (HERE/'FIXED-BINARY-QUADRATIC-RANK-PACKING-DESCENT-REPLAY.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':main()
