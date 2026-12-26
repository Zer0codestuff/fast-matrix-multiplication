#!/usr/bin/env python3
"""Exact standard-library replay of the trace-linearized lift.

All actual K-linear operators are represented in a fixed binary coordinate
basis. A K-rank-one atom is checked by its d coupled binary columns/rows,
not by counting binary products as K products. Two full positive-one-in-three
SAT fixtures for each of q=4,8. No numerical arithmetic.
"""
import itertools,json

def rank(rows):
 p={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in p:x^=p[i]
   else:p[i]=x;break
 return len(p)
def insert(p,x):
 while x:
  i=x.bit_length()-1
  if i in p:x^=p[i]
  else:p[i]=x;return True
 return False
def ident(n):return [1<<i for i in range(n)]
def add(A,B):return [a^b for a,b in zip(A,B)]
def tr(A,n):return [sum(((a>>j)&1)<<i for i,a in enumerate(A)) for j in range(n)]
def cols(A,indices):return [sum(((a>>j)&1)<<i for i,j in enumerate(indices)) for a in A]
def mul(A,B):
 C=[]
 for a in A:
  x=0
  while a:
   b=a&-a;x^=B[b.bit_length()-1];a^=b
  C.append(x)
 return C
def inv(A):
 n=len(A);M=[a|(1<<(n+i)) for i,a in enumerate(A)]
 for i in range(n):
  p=next((j for j in range(i,n) if M[j]>>i&1),None)
  if p is None:return None
  M[i],M[p]=M[p],M[i]
  for j in range(n):
   if j!=i and M[j]>>i&1:M[j]^=M[i]
 return [a>>n for a in M]
def bdiag(A,B):return A+[b<<len(A) for b in B]
def embed_block(A,i,j,M):
 for k,r in enumerate(M):A[i+k]^=r<<j
def mod(a,f):
 while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
 return a
def fm(a,b,f):
 x=0
 while b:
  if b&1:x^=a
  b>>=1;a<<=1
  if a.bit_length()==f.bit_length():a^=f
 return x
def fp(a,n,f):
 r=1
 while n:
  if n&1:r=fm(r,a,f)
  a=fm(a,a,f);n>>=1
 return r
def gcd(a,b):
 while b:a,b=b,mod(a,b)
 return a
def irr(f,d):
 x=2
 for j in range(1,d+1):
  x=fm(x,x,f)
  if j<=d//2 and gcd(x^2,f)!=1:return False
 return x==2
def irred(d):return next((1<<d)|x for x in range(1,1<<d,2) if irr((1<<d)|x,d))
def prodpoly(p,r,ff):
 z=[0]*(len(p)+len(r)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(r):z[i+j]^=fm(a,b,ff)
 return z

class Field:
 def __init__(self,d):
  self.d=d;self.q=1<<d;self.f=irred(d);self.g=irred(4*d);self.Q=1<<(4*d)
  assert irr(self.f,d) and irr(self.g,4*d)
  def evf(z):
   s=0
   for j in reversed(range(d+1)):s=fm(s,z,self.g)^((self.f>>j)&1)
   return s
  root=next(x for x in range(self.Q) if not evf(x))
  eb=[fp(root,j,self.g) for j in range(d)];assert rank(eb)==d
  self.emb=[0]*self.q
  for x in range(self.q):
   z=0
   for j,e in enumerate(eb):
    if x>>j&1:z^=e
   self.emb[x]=z
  self.bas=[];p={}
  for z in range(1,self.Q):
   v=[fm(z,e,self.g) for e in eb]
   if rank(self.bas+v)>len(self.bas):
    assert rank(self.bas+v)==len(self.bas)+d
    self.bas+=v
   if len(self.bas)==4*d:break
  self.coord={}
  for x in range(self.Q):
   y=0
   for j,b in enumerate(self.bas):
    if x>>j&1:y^=b
   self.coord[y]=x
  assert len(self.coord)==self.Q
  self.scalars=[tr([fm(x,1<<j,self.f) for j in range(d)],d) for x in range(self.q)]
 def orbit(self,x):
  s=set()
  while x not in s:s.add(x);x=fp(x,self.q,self.g)
  return frozenset(s)
 def kmat(self,x):return tr([self.coord[fm(x,b,self.g)] for b in self.bas],4*self.d)
 def sk(self,x,n):
  d=self.d;return [a<<(d*i) for i in range(n) for a in self.scalars[x]]
 def scale(self,x,A):return mul(self.sk(x,len(A)//self.d),A)
 def trace(self,x):
  z=0
  for i in range(self.d):z^=x;x=fm(x,x,self.f)
  assert z in (0,1);return z
 def h(self,x):
  e=self.trace(x);roots=[y for y in range(self.q) if self.trace(y)==e and y!=x]
  p=[1]
  for y in roots:p=prodpoly(p,[y,1],self.f)
  a=self.q//2;assert len(p)==a
  # h values are exactly indicator at roots.
  for y in roots+[x]:
   v=0
   for b in p[::-1]:v=fm(v,y,self.f)^b
   assert v==int(y==x)
  return p

def fixture(F,clause):
 d=F.d;q=F.q;a=q//2
 # One clause, separate occurrence copies with equality along repeated names.
 pairs=list(clause)+['aux']*3;N=2*len(pairs)
 c=[0]*N;blocks=[]
 def cell(p,t):
  j=2*p+t;v=4*j+c[j];c[j]+=1;assert c[j]<=4;return v
 def swap(p,t,r,s):blocks.append(([cell(p,t),cell(r,s)],[[0,1],[1,0]]))
 for p in range(6):swap(p,0,p,1)
 for v in sorted(set(clause)):
  ps=[i for i,x in enumerate(clause) if v==x]
  for p,r in zip(ps,ps[1:]):swap(p,1,r,0);swap(p,0,r,1)
 G=[[0]*6 for _ in range(6)]
 for i in range(3):
  G[i][i]=G[i+3][i+3]=1
  for j in range(3):G[i][j+3]=i^j;G[i+3][j]=1
 blocks.append(([cell(i,1) for i in range(6)],G))
 blocks.append(([cell(i,0) for i in range(6)],[list(row) for row in zip(*G)]))
 for p in range(6):
  while c[2*p]<4:swap(p,0,p,1)
 assert c==[4]*N
 n=4*N;nd=n*d;m=2*nd
 S=[0]*nd
 for cells,G in blocks:
  for i,j in itertools.product(range(len(cells)),repeat=2):
   embed_block(S,cells[i]*d,cells[j]*d,F.scalars[G[i][j]])
 assert inv(S);Sd=bdiag(S,S)
 # Literal block complementary ranks for all pair choices.
 yes=[]
 for mask in range(64):
  sel={2*p+((mask>>p)&1) for p in range(6)}
  ok=True
  for cells,G in blocks:
   chosen=[i for i,x in enumerate(cells) if x//4 in sel]
   other=[i for i in range(len(cells)) if i not in chosen]
   if len(chosen)!=len(other):ok=False;break
   A=[0]*(len(other)*d)
   for i,j in itertools.product(range(len(other)),repeat=2):
    embed_block(A,i*d,j*d,F.scalars[G[other[i]][chosen[j]]])
   if rank(A)!=len(A):ok=False;break
  if ok:yes.append(sel)
 truth=any(sum(dict(zip(sorted(set(clause)),bits))[x] for x in clause)==1 for bits in itertools.product(range(2),repeat=len(set(clause))))
 assert bool(yes)==truth
 I=ident(m);I0=ident(nd);C0=I0+[0]*nd
 def build(R):
  D0=[r^(1<<(nd+i)) for i,r in enumerate(R)]+[r^(1<<i)^(1<<(nd+i)) for i,r in enumerate(R)]
  return mul(Sd,D0),D0
 R=[0]*nd;seen=set();tries=0
 P,D0=build(R);assert inv(add(I,P))
 for j in range(N):
  for x in range(2,F.Q):
   o=F.orbit(x)
   if len(o)!=4 or o in seen:continue
   for k,row in enumerate(F.kmat(x)):R[4*d*j+k]=row<<(4*d*j)
   P,D0=build(R);tries+=1
   if inv(add(I,P)):seen.add(o);break
  else:raise RuntimeError('fixture roots exhausted')
 T=inv(add(I,P));assert T and inv(T) and inv(add(I,T)) and inv(add(T,C0)) and inv(add(add(I,T),C0))
 comm=add(mul(T,C0),mul(C0,T));assert inv(comm)
 D4=add(mul(D0,C0),mul(C0,D0));assert comm==mul(T,mul(Sd,mul(D4,T)))
 # Actual binary representation of K-linear companion and projection.
 Lb=a*m;L=Lb//d;k=L//q;Ib=ident(Lb)
 B=[0]*Lb;C=[0]*Lb
 for j in range(a):
  embed_block(C,j*m,j*m,C0)
  if j+1<a:embed_block(B,(j+1)*m,j*m,I)
 # f(x)−x^a has monomials x^(2^j), j<d−1; constant coefficient T.
 embed_block(B,0,(a-1)*m,T)
 for j in range(d-1):embed_block(B,(1<<j)*m,(a-1)*m,I)
 assert mul(C,C)==C
 for lam,t in itertools.product(range(q),repeat=2):
  A=add(add(B,F.sk(lam,L)),F.scale(t,C));assert rank(A)==Lb
 # Check all actual restricted conjugates and difference formula on full basis,
 # using products Q*(B−λ I)=(B−λ I)*C to avoid repeated inversions.
 for lam in range(q):
  e=F.trace(lam);Te=add(T,ident(m) if e else [0]*m);H=mul(comm,inv(Te))
  Q=C.copy();p=1
  for j in range(a):
   embed_block(Q,0,j*m,F.scale(p,H));p=fm(p,lam,F.f)
  G=add(B,F.sk(lam,L))
  assert mul(Q,G)==mul(G,C)
  assert mul(Q,Q)==Q
 # Construct optimal tape for a literal YES module selection.
 actual=0
 if truth:
  sel=sorted(yes[0]);xcols=[];eigen=[]
  for half in range(2):
   for module in sel:
    for j in range(4):
     xcols.append(half*nd+(4*module+j)*d);eigen.append(1-half)
  assert len(xcols)==k
  ST=tr(Sd,m)
  allcols=[];labs=[];cs=[]
  for lam in range(q):
   e=F.trace(lam);p=F.h(lam)
   # e=1 gives X, e=0 gives P X=S_d X. Choose C eigenbasis in each.
   for x,ev in zip(xcols,eigen):
    for b in range(d):
     z=(1<<(x+b)) if e else ST[x+b]
     # scalar multiply z coordinatewise by p_j, exact actual K multiplication
     w=0
     for j,pj in enumerate(p):
      u=0
      for r in range(m//d):
       v=(z>>(d*r))&(q-1)
       u|=fm(v,pj,F.f)<<(d*r)
      w|=u<<(j*m)
     allcols.append(w)
    labs.append(lam);cs.append(ev)
  assert len(allcols)==Lb
  V=tr(allcols,Lb);Vi=inv(V);assert Vi
  outs=[[0]*Lb for _ in range(3)]
  def add_atom(Ucols,rows,ys):
   x=[0]*Lb
   for col,row in zip(Ucols,rows):
    while col:
     b=col&-col;x[b.bit_length()-1]^=row;col^=b
   for j,v in enumerate(ys):
    if v:outs[j]=add(outs[j],F.scale(v,x) if v!=1 else x)
  for i,(lam,ev) in enumerate(zip(labs,cs)):
   add_atom(allcols[d*i:d*(i+1)],Vi[d*i:d*(i+1)],[1,lam,ev])
  assert outs[0]==Ib and outs[2]==C
  E=add(B,outs[1]);assert rank(E)==k*d
  Et=tr(E,Lb)
  # Select literal K-column basis of E and complete to an actual K basis.
  pp={};Y=[]
  for i in range(L):
   v=Et[d*i:d*(i+1)]
   if insert(pp,v[0]):
    for w in v[1:]:assert insert(pp,w)
    Y+=v
  assert len(Y)==k*d
  for i in range(L):
   v=[1<<(d*i+b) for b in range(d)]
   if insert(pp,v[0]):
    for w in v[1:]:assert insert(pp,w)
    Y+=v
  assert len(Y)==Lb
  Yi=inv(tr(Y,Lb));assert Yi
  Erows=mul(Yi,E)
  assert all(x==0 for x in Erows[k*d:])
  for i in range(k):add_atom(Y[d*i:d*(i+1)],Erows[d*i:d*(i+1)],[0,1,0])
  assert outs==[Ib,B,C]
  actual=L+k
 return dict(q=q,clause=clause,yes=truth,module_complement_assignments=len(yes),candidate_determinants=tries,order=L,contract_ranks=q*q,conjugate_identities=q,actual_atoms=actual,ordered_coefficients=(3*L*L if actual else 0))

out=[]
for d in (2,3):
 F=Field(d)
 for clause in ('xyz','xxx'):
  out.append(fixture(F,clause))
print(json.dumps(dict(fixtures=out,actual_atoms=sum(x['actual_atoms'] for x in out),ordered_coefficients=sum(x['ordered_coefficients'] for x in out)),indent=2,sort_keys=True))
