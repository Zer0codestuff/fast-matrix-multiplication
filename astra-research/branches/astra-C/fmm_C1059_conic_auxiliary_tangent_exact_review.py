#!/usr/bin/env python3
"""Independent exact control of C1054 local conic lemma on real decompositions,
not a brute-force exclusion: these controls deliberately have r>3t."""
import itertools,random,json
from collections import Counter
def run(q):
 K=range(q); rng=random.Random(1059+q); count=Counter()
 def a(x,y):return x^y if q==8 else (x+y)%q
 def n(x):return x if q==8 else -x%q
 def m(x,y):
  if q!=8:return x*y%q
  z=0
  while y:
   if y&1:z^=x
   y>>=1;x<<=1
   if x&8:x^=11
  return z
 def inv(x):return next(y for y in K if m(x,y)==1)
 def sm(v):
  z=0
  for x in v:z=a(z,x)
  return z
 def mm(A,B):return [[sm(m(x,y)for x,y in zip(row,col)) for col in zip(*B)]for row in A]
 def tr(A):return list(map(list,zip(*A)))
 def eye(d):return [[int(i==j)for j in range(d)]for i in range(d)]
 def plus(A,B):return [[a(x,y)for x,y in zip(r,s)]for r,s in zip(A,B)]
 def neg(A):return [[n(x)for x in r]for r in A]
 def red(A,w):
  B=[];P=[]
  for row in A:
   z=row.copy()
   for i,x in zip(P,B):
    if z[i]:z=[a(b,n(m(z[i],v)))for b,v in zip(z,x)]
   if any(z):
    i=next(i for i,v in enumerate(z)if v);z=[m(inv(z[i]),b)for b in z];P.append(i);B.append(z)
  for j in range(len(P)-1,-1,-1):
   for i in range(j):
    k=P[j]
    if B[i][k]:B[i]=[a(x,n(m(B[i][k],y)))for x,y in zip(B[i],B[j])]
  return B,P
 def rank(A):return len(red(A,len(A[0])if A else 0)[1])
 def null(A,w):
  B,P=red(A,w); V=[]
  for j in range(w):
   if j in P:continue
   v=[0]*w;v[j]=1
   for i,k in enumerate(P):v[k]=n(B[i][j])
   V.append(v)
  return V
 def inverse(A):
  d=len(A);B,P=red([x+y for x,y in zip(A,eye(d))],2*d)
  assert sorted(P)==list(range(d))
  out=[[0]*d for i in range(d)]
  for i,t in enumerate(P):out[t]=B[i][d:]
  assert mm(A,out)==eye(d)
  return out
 def choose_vec(d):
  while True:
   t=[rng.randrange(q)for _ in range(d)]
   if any(t):return t
 for H,L in [(1,1),(2,1),(2,2)]:
  t=H+L;dim=2*t
  for sg in range(10):
   gate=[]
   for w,i,j in itertools.product(range(t),range(2),range(2)):
    gate.append(([int(x==2*i+j)for x in range(4)],
                 [int(x==i*t+w)for x in range(dim)],
                 [int(x==j*t+w)for x in range(dim)]))
   for k in range(sg%5):
    head=choose_vec(4);out=[0]*dim;inp=[0]*dim
    for i,b in zip([rr*t+w for rr in range(2) for w in range(H)],choose_vec(2*H)):out[i]=b
    for i,b in zip([rr*t+w for rr in range(2) for w in range(H,t)],choose_vec(2*L)):inp[i]=b
    gate.append((head,out,inp))
   while True:
    X0=choose_vec(4);a0,b0,c0,d0=X0
    if not a(m(a0,d0),n(m(b0,c0))):continue
    M0=[[a0,b0],[c0,d0]]
    def sc(e,X):return sm(m(a,b)for a,b in zip(e,X))
    vals=[sc(e,X0)for e,x,y in gate]
    if all(vals):break
   S0=inverse(M0);I0=eye(dim)
   def kron(X):
    return [[X[i//t][j//t] if i%t==j%t else 0 for j in range(dim)]for i in range(dim)]
   # Short relabel and output preconditioning so actual identity slice is exactly I.
   rows=[(list(f),x,y) for f,x,y in gate]
   def slice0(X):
    z=[v for u in mm(M0,X) for v in u]
    D=[sc(f,z)for f,x,y in rows]
    W=tr([[m(c,v)for v in x]for c,(f,x,y) in zip(D,rows)])
    return mm(kron(S0),mm(W,[y for f,x,y in rows]))
   A0=slice0(eye(2)); invA=inverse(A0); 
   B=[y for f,x,y in rows]
   W=mm(invA,mm(kron(S0),tr([[m(c,v)for v in x]for c,(f,x,y) in zip(vals,rows)])))
   assert mm(W,B)==I0
   k=len(rows);E=plus(eye(k),neg(mm(B,W)))
   for w1,w2 in itertools.product(range(t),range(t)):
    if w1>=H:
     # identity and triangular cross orientation sanity
     assert all(A0[i*t+w1][j*t+w2]==int(i==j and w1==w2)for i,j in itertools.product(range(2),repeat=2))
   def coeff(X):
    v=[b for row in mm(M0,X)for b in row]
    return [m(sc(f,v),inv(c))for c,(f,_,_) in zip(vals,rows)]
   def ux(X):
    D=coeff(X)
    return mm(tr(E),[[m(y,d)for y in row]for d,row in zip(D,tr(W))])
   block=[i*t+w for i in range(2)for w in range(H,t)]
   for u in [(1,s)for s in K]+[(0,1)]:
    z=(0,1) if u[0]else (1,0)
    P0=[[u[0],z[0]],[u[1],z[1]]];P1=inverse(P0)
    def cj(X):return mm(mm(P0,X),P1)
    A,B0,C=[cj(X)for X in ([[1,0],[0,0]],[[0,1],[0,0]],[[0,0],[1,0]])]
    aA,aB,aC=[coeff(X)for X in (A,B0,C)]
    R=ux(A)+ux(B0);R=[[row[j]for j in block]for row in R]
    U=[[row[j]for j in block]for row in ux(C)]+[[0]*len(block)for _ in range(k)]
    N=null(R,len(block));Ncol=tr(N)
    if N:
     K0=rank(R); D=mm(U,Ncol)
     assert rank([r+d for r,d in zip(R,D)])==K0+len(N)
     for v in N:
      w=[0]*dim
      for i,z in zip(block,v):w[i]=z
      term=[sm(m(z,x)for z,x in zip(row,w))for row in tr(W)]
      assert all(aA[i]==aB[i]==0 for i,c in enumerate(term)if c)
     count['nonzero-kernel-fibers']+=1
     count['independent-tangents']+=len(N)
    count['fibers']+=1
   count['tensors']+=1
 return dict(count)
if __name__=="__main__":
 print(json.dumps({q:run(q) for q in (8,11,101)},indent=2))
