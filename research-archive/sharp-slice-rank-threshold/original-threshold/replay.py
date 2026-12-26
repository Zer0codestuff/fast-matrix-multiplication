#!/usr/bin/env python3
"""Independent actual optimal tape construction replay, small finite fields.
No use of symbolic polynomial-matrix realization or the proof's canonical gauge.
Finite-field Gaussian elimination, randomized finite candidate control banks
with exact certificates. Seed fixed; a trial cap is a replay limit, not theorem.
"""
import itertools,random,json,math
from collections import Counter
class Field:
 def __init__(self,p,d=1,mod=None):
  self.p,self.d,self.q=p,d,p**d
  q=self.q; digits=lambda x:[x//p**i%p for i in range(d)]
  enc=lambda a:sum((x%p)*p**i for i,x in enumerate(a))
  self.digits=[digits(x) for x in range(q)]
  self.add=[[enc([a+b for a,b in zip(self.digits[x],self.digits[y])]) for y in range(q)] for x in range(q)]
  self.neg=[enc([-a for a in self.digits[x]]) for x in range(q)]
  def mul(x,y):
   c=[0]*(2*d-1)
   for i,a in enumerate(self.digits[x]):
    for j,b in enumerate(self.digits[y]):c[i+j]=(c[i+j]+a*b)%p
   for i in range(2*d-2,d-1,-1):
    for j,a in enumerate(mod):c[i-d+j]=(c[i-d+j]-c[i]*a)%p
   return enc(c[:d])
  self.mul=[[mul(x,y) for y in range(q)] for x in range(q)]
  self.inv=[0]+[next(y for y in range(1,q) if self.mul[x][y]==1) for x in range(1,q)]
 def sum(self,x): 
  a=0
  for b in x:a=self.add[a][b]
  return a
 def dot(self,x,y):return self.sum(self.mul[a][b] for a,b in zip(x,y))
 def mv(self,A,x):return [self.dot(row,x) for row in A]
 def mm(self,A,B):return [[self.dot(row,col) for col in zip(*B)] for row in A]
 def sub(self,A,B):return [[self.add[a][self.neg[b]] for a,b in zip(ar,br)] for ar,br in zip(A,B)]
 def scale(self,A,x):return [[self.mul[x][a] for a in ar] for ar in A]
 def poly(self,a,b):
  c=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):c[i+j]=self.add[c[i+j]][self.mul[x][y]]
  return c
 def ev(self,a,x):
  y=0
  for b in reversed(a):y=self.add[self.mul[y][x]][b]
  return y
 def irreducible(self,d):
  assert d in (2,3)
  return next(tuple(a)+(1,) for a in itertools.product(range(self.q),repeat=d) if all(self.ev(list(a)+[1],x) for x in range(self.q)))
 def rref(self,A,n=None):
  A=[row[:] for row in A]
  if n is None:n=len(A[0]) if A else 0
  piv=[];h=0
  for j in range(n):
   k=next((i for i in range(h,len(A)) if A[i][j]),None)
   if k is None:continue
   A[h],A[k]=A[k],A[h];inv=self.inv[A[h][j]]
   A[h]=[self.mul[inv][a] for a in A[h]]
   for i,row in enumerate(A):
    if i!=h and row[j]:
     z=self.neg[row[j]];A[i]=[self.add[a][self.mul[z][b]] for a,b in zip(row,A[h])]
   piv.append(j);h+=1
   if h==len(A):break
  return A,piv
 def rank(self,A,n=None):return len(self.rref(A,n)[1])
 def null(self,A,n):
  R,p=self.rref(A,n);K=[]
  for j in range(n):
   if j in p:continue
   x=[0]*n;x[j]=1
   for i,k in enumerate(p):x[k]=self.neg[R[i][j]]
   K.append(x)
  return K
 def inverse(self,A):
  n=len(A);R,p=self.rref([row+e for row,e in zip(A,eye(n))]);assert p==list(range(n))
  return [row[n:] for row in R]
 def lin(self,cols,c,n):
  return [self.dot(row,c) for row in zip(*cols)] if cols else [0]*n
class Basis:
 def __init__(self,F,n):self.F,self.n,self.pivs=F,n,{}
 def add(self,v):
  v=list(v);F=self.F
  for j,w in sorted(self.pivs.items()):
   if v[j]:z=F.neg[v[j]];v=[F.add[a][F.mul[z][b]] for a,b in zip(v,w)]
  j=next((i for i,x in enumerate(v) if x),None)
  if j is None:return False
  self.pivs[j]=[F.mul[F.inv[v[j]]][a] for a in v];return True
 def __len__(self):return len(self.pivs)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def zeros(m,n):return [[0]*n for _ in range(m)]
def tr(A):return [list(c) for c in zip(*A)]
def nil(e):return [[int(i==j+1) for j in range(e)] for i in range(e)]
def diag(blocks):
 N=sum(len(A) for A,B,rows,cols in blocks);A=zeros(N,N);B=zeros(N,N);keepR=[];keepC=[];h=0
 for a,b,rr,cc in blocks:
  n=len(a)
  for i in range(n):A[h+i][h:h+n]=a[i];B[h+i][h:h+n]=b[i]
  keepR += [h+i for i in rr];keepC += [h+i for i in cc];h+=n
 return A,B,keepR,keepC
def companion(F,p):
 n=len(p)-1;assert p[-1]==1;A=nil(n)
 for i in range(n):A[i][-1]=F.neg[p[i]]
 return A
def make(F,spec):
 q=F.q;d=Counter();j=Counter();h=Counter();g=0;E=[];blocks=[];sing=[]
 for t,arg,e in spec:
  if t=='J':
   A=nil(e);B=eye(e)
   if arg==q:A,B=B,A
   else:
    for i in range(e):A[i][i]=arg
   g+=e;d[arg]+=1;j[arg]+=e>=2
  elif t=='P':
   f=F.irreducible(arg);poly=[1]
   for _ in range(e):poly=F.poly(poly,f)
   A=companion(F,poly);B=eye(arg*e);g+=arg*e;h[f]+=1
  else:
   E.append(e);sing.append((t,e));continue
  N=len(A);blocks.append((A,B,range(N),range(N)))
 D=g-sum(d.values())+sum(max(e-q,0) for e in E)
 k=max([math.ceil(D/q),0]+list(j.values())+list(h.values()))
 for t,e in sing:
  # Right shift with kernel (t^e,s*t^{e-1},...,s^e); final row arbitrary homogeneous determinant.
  roots=list(range(q+1))[:min(q+1,e+1)]
  if e>q:
   root=next(x for x in range(q+1) if j[x]<k);j[root]+=1
   roots += [root]*(e-q)
  p=[1]
  for a in roots:p=F.poly(p,[0,1] if a==q else [1,F.neg[a]])
  assert len(p)==e+2
  A=zeros(e+1,e+1);B=zeros(e+1,e+1)
  for i in range(e):A[i][i]=1;B[i][i+1]=1
  A[e][e]=p[e+1]
  for i in range(e+1):B[e][i]=F.neg[p[i]]
  if t=='L':A,B=tr(A),tr(B);rr,cc=range(e+1),range(e)
  else:rr,cc=range(e),range(e+1)
  blocks.append((A,B,rr,cc))
 A,B,rr,cc=diag(blocks);return A,B,rr,cc,k,D

def construct(F,A,B,k,rng):
 """Direct independent control search, no canonical defect gauge."""
 n=len(A);q=F.q;ker=F.null(B,n);rb=n-len(ker)
 mats=[F.sub(A,F.scale(B,a)) for a in range(q)]
 # H = intersection of actual finite contraction images (computed dually).
 H=F.null([z for M in mats for z in F.null(tr(M),n)],n)
 for it in range(1,4097):
  U=[F.lin(H,[rng.randrange(q) for _ in H],n) for a in range(k)]
  if F.rank(U,n)!=k:continue
  # Find independent finite directions under the map B.
  bases=Basis(F,n);Xs=[];Ys=[];labels=[]
  for a,M in enumerate(mats):
   NU=tr(F.scale(U,F.neg[1])) if U else [[] for i in range(n)]
   for z in F.null([ar+ur for ar,ur in zip(M,NU)],n+k):
    x=z[:n];y=F.mv(B,x)
    if bases.add(y):Xs.append(x);Ys.append(y);labels.append(a)
   if len(bases)==rb:break
  if len(bases)!=rb:continue
  # Complete output for infinity: first independent A(z), then use U to fill missing images.
  remaining=[]
  for z in ker:
   y=F.mv(A,z)
   if bases.add(y):Xs.append(z);Ys.append(y);labels.append(q)
   else:remaining.append((z,y))
  for z,y in remaining:
   for u in U:
    v=[F.add[a][b] for a,b in zip(y,u)]
    if bases.add(v):Xs.append(z);Ys.append(v);labels.append(q);break
   else:break
  if len(bases)!=n:continue
  assert len(Xs)==n and F.rank(Xs)==n
  Xt=F.inverse(tr(Xs));atoms=[]
  for i,(a,y,b) in enumerate(zip(labels,Ys,Xt)):
   atoms.append((1,0,y,b) if a==q else (a,1,y,b))
  def calc(terms):
   return tuple([[F.sum(F.mul[F.mul[t[z]][t[2][i]]][t[3][j]] for t in terms) for j in range(n)]for i in range(n)]for z in (0,1))
  Ac,Bc=calc(atoms);assert Bc==B
  # A−Ac is ordinary rank-k correction; exact dyadic decomposition.
  R,piv=F.rref(F.sub(A,Ac));assert len(piv)==k,(F.q,n,k,len(piv))
  correction=F.sub(A,Ac);Y=[[row[j] for row in correction] for j in piv]
  for y,b in zip(Y,R[:len(piv)]):atoms.append((1,0,y,b))
  assert calc(atoms)==(A,B)
  return atoms,it
 raise Exception(('search cap',q,n,k))
def verify(F,A,B,rr,cc,k,atoms):
 n=len(A);assert len(atoms)==n+k
 for a,b,y,x in atoms:
  assert a or b
  assert any(y[i] for i in rr) and any(x[j] for j in cc),('vanishing term',F.q,len(rr),len(cc))
 for M,z in [(A,0),(B,1)]:
  for i in rr:
   for j in cc:
    assert M[i][j]==F.sum(F.mul[F.mul[t[z]][t[2][i]]][t[3][j]] for t in atoms)
 return 2*len(rr)*len(cc)
def main():
 rng=random.Random(12472231);stats=[]
 for p,d,mod in [(2,1,[]),(3,1,[]),(2,2,[1,1]),(5,1,[]),(7,1,[]),(2,3,[1,1,0]),(3,2,[1,0]),(11,1,[])]:
  F=Field(p,d,mod);q=F.q
  # Nonzero constants, all projective support; singular indices both sides with deficient capacity.
  tests=[[('J',a,1)] for a in range(q+1)]
  tests += [[('J',a,1) for a in range(q+1)],
            [('J',a,2) for a in range(q+1)],
            [('J',q,q+2)],[('J',0,q+3)],
            [('P',2,1),('J',q,3),('J',2%q,3)],
            [('P',2,2),('P',2,1),('P',3,2),('J',q,2)],
            [('R',0,1),('L',0,1)],
            [('R',0,q+3),('L',0,q+2),('J',q,2)],
            [('L',0,q),('R',0,q+1)],
            [('R',0,2),('R',0,1),('L',0,q+1),('P',2,1)]]
  for _ in range(24):
   spec=[]
   for _ in range(rng.randint(1,4)):
    t=rng.choice('JJJPLR')
    spec.append((t,rng.randrange(q+1) if t=='J' else rng.choice([2,3]) if t=='P' else 0,rng.randint(1,4) if t!='P' else rng.randint(1,2)))
   tests.append(spec)
  coeff=terms=trials=maxtr=none=0
  for spec in tests:
   A,B,rr,cc,k,D=make(F,spec);assert len(A)>0
   n=len(A);noinv=all(F.rank(F.sub(A,F.scale(B,a)))<n for a in range(q)) and F.rank(B)<n
   none+=noinv
   atoms,it=construct(F,A,B,k,rng)
   coeff+=verify(F,A,B,rr,cc,k,atoms);terms+=len(atoms);trials+=it;maxtr=max(maxtr,it)
  stats.append(dict(q=q,fixtures=len(tests),no_invertible_base_contraction=none,ordered_original_coeffs=coeff,optimal_terms=terms,trial_count=trials,max_trials=maxtr))
  print(json.dumps(stats[-1]),flush=True)
 print(json.dumps(dict(status='PASS',total_fixtures=sum(s['fixtures'] for s in stats),total_ordered_original_coeffs=sum(s['ordered_original_coeffs'] for s in stats),total_terms=sum(s['optimal_terms'] for s in stats)),sort_keys=True))
if __name__=='__main__':main()
