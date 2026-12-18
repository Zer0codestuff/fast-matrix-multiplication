"""Globally align the 313 rational lift with native integer products by a GL gauge modulo 4."""
from fmm_a141_wells_native_freeze import *
import numpy as np
def norm4(t):
    t0=[];s=1
    for v in t:
        y=list(v);u=next((x for x in y if x%2),None)
        if u is None:raise ValueError('zero residue factor')
        s=s*u%4;t0.append(tuple(u*x%4 for x in y))
    return tuple(t0),s
def trans_eq(B,N,D,i,shift):
    t=[];r=[]
    offs=[shift[k] for k in range(3)]
    for k in range(3):
       m,n=D[k],D[(k+1)%3]
       O=[]
       for a,b in product(range(m),range(n)):
          x=(N[k][a*n+b]-B[k][a*n+b])%4
          assert x%2==0
          z=x//2
          for j in range(m):
             if B[k][j*n+b]%2:z^=1<<(1+offs[k]+a*m+j)
          for j in range(n):
             if B[k][a*n+j]%2:z^=1<<(1+offs[(k+1)%3]+j*n+b)
          O.append(z)
       p=next(j for j,x in enumerate(B[k]) if x%2)
       w=O[p];r.append(w)
       for j,v in enumerate(O):
          v^=w if B[k][j]%2 else 0
          if v:t.append(v)
    t.append(r[0]^r[1]^r[2])
    return t

def add(B,rows):
    C=B.copy()
    for x in rows:
        while x>1:
          q=x&~1;j=(q&-q).bit_length()-1
          if j not in C:C[j]=x;break
          x^=C[j]
        else:
          if x:return None
    return C
def main():
  import sys
  s0,s1,out=map(Path,sys.argv[1:]);sh,B=data(s0);d,N=data(s1);assert d==sh
  N0=Lift(B,N,sh);idx=N0.map
  B0=[tuple(tuple(x.numerator*pow(x.denominator,-1,4)%4 for x in w) for w in t) for t in B]
  W=[tuple(tuple(int(x)%4 for x in w) for w in t) for t in N]
  offs=[0,sh[0]**2,sh[0]**2+sh[1]**2]
  C=[];H={}
  before=sum(norm4(B0[i])==norm4(W[j]) for i,j in idx.items())
  for i,j in idx.items():
     Q=trans_eq(B0[i],W[j],sh,i,offs)
     R=add({},Q)
     if R is not None:H[i]=Q
  T=list(H);rng=Random(55019);best=[];bs={}
  for k in range(80):
      A={} ;L=[]
      if k==0:T.sort(key=lambda i:len(H[i]))
      else:T.sort(key=lambda i:len(H[i])+rng.random()*100)
      for i in T:
         a=add(A,H[i])
         if a is not None:A=a;L.append(i)
      if len(L)>len(best):best=L;bs=A
  x=1
  for i,w in sorted(bs.items(),reverse=True):x|=((x&w).bit_count()%2)<<i
  assert all((x&w).bit_count()%2==0 for i in best for w in H[i])
  P=[]
  for k,n in enumerate(sh):P.append(np.asarray([[(x>>(1+offs[k]+i*n+j))&1 for j in range(n)] for i in range(n)],dtype=np.int64))
  I=[np.eye(n,dtype=np.int64) for n in sh]
  C=[]
  for t in B0:
     R=[]
     for k,w in enumerate(t):
        m,n=sh[k],sh[(k+1)%3];W0=np.asarray(w,dtype=np.int64).reshape(m,n)
        z=(I[k]+2*P[k])@W0@(I[(k+1)%3]+2*P[(k+1)%3])%4
        R.append(tuple(z.reshape(-1).tolist()))
     C.append(tuple(R))
  new=[i for i,j in idx.items() if norm4(C[i])==norm4(W[j])]
  assert set(best)<=set(new)
  K=dict(format=sh,binary_rank=len(B),native_rank=len(N),shared_binary_products=len(idx),
      exact_products_mod4_before=before,individually_alignable_products=len(H),exact_products_mod4_after=len(new),
      aligned_slots=new,linear_constraints_rank=len(bs),gauge_bits_matrix=[A.tolist() for A in P],
      scope='Constructive found-GF2-linear global gauge, not proof of optimal alignment. Source lift already exists modulo 4.')
  with out.open('x') as q:json.dump(K,q,indent=2);q.write('\n')
  print(K,flush=True)
if __name__=='__main__':main()
