"""Ring tape, incidence quotient/lift and full translated-dense fixtures."""
from itertools import product
from collections import Counter
import json
from pathlib import Path
from replay_exact_shared_error import GF
from replay_hermitian_dual_banks import setup
from replay_reciprocal_orbit import signed,nmul
HERE=Path(__file__).parent

def kernels(k):
 B=[1,0]*k; A=B.copy()
 P=[(tuple(A),tuple(B),(1,)*k)]
 for i in range(k):
  U=A.copy();V=B.copy()
  U[2*i:2*i+2]=0,1;V[2*i:2*i+2]=0,-1
  P.append((tuple(U),tuple(V),tuple(-int(i==j) for j in range(k))))
 for i,j in product(range(k),repeat=2):
  if i==j:continue
  U=[0]*(2*k);V=[0]*(2*k);U[2*i:2*i+2]=1,-1;V[2*j]=1
  P.append((tuple(U),tuple(V),tuple(-int(i==l)for l in range(k))))
  U=U.copy();V=V.copy();U[2*i+1]=0;V[2*j+1]=1
  P.append((tuple(U),tuple(V),tuple(-int(j==l)for l in range(k))))
 return P

def exact_local(k):
 Z=Counter()
 for A,B,W in kernels(k):
  O=[[(i,c)for i,c in enumerate(V) if c] for V in (A,B,W)]
  for (i,u),(j,v),(l,w) in product(*O):
   assert u in (-1,1) and v in (-1,1) and w in (-1,1)
   Z[i,j,l]+=u*v*w
 assert {p:w for p,w in Z.items()if w}=={(2*i+z,2*i+z,i):1 for i in range(k)for z in range(2)}
 return (2*k)**2*k

def schedule(n):
 G,bar,N,T=setup(n);q=G.q
 qlist=list(range(q));f=tuple(G.neg(x) for x in bar)
 S0=[s for s in range(1,q)if N[s]==1 and s<G.neg(s)]
 sets={t:[{G.add(t,f[s]),G.sub(t,f[s])}for s in S0]for t in qlist}
 assert all(len(set.union(*ss))==2*len(ss) for ss in sets.values())
 # Finite examples: deterministically delete from the full legal bank until maximal.
 import random
 best=None
 for seed in range(3):
  S=set(qlist);Z=qlist.copy();random.Random(seed).shuffle(Z)
  for t in Z:
   S.remove(t)
   if not all(any(A<=S for A in sets[n])for n in qlist):S.add(t)
  if best is None or len(S)<len(best):best=S
 S=best
 D={}
 for t,ss in sets.items():D[t]=next(s for s,A in zip(S0,ss,strict=True)if A<=S)
 return G,f,D,S

def ngadd(A,*Q):
 return tuple(a+sum(q[i]for q in Q) for i,a in enumerate(A))
def ngneg(A):return tuple(-a for a in A)
def evaluate(ring,A,B,cache,group):
 PP=[]
 AA=tuple(A[e]for e,p in group);BB=tuple(B[p]for e,p in group)
 sa=ngadd(AA[0][0],*(v[0]for v in AA[1:]));sb=ngadd(BB[0][0],*(v[0]for v in BB[1:]))
 Z=ring(sa,sb)
 for i,(l,p) in enumerate(group):
  lhs=ngadd(sa,ngneg(AA[i][0]),AA[i][1]);rhs=ngadd(sb,ngneg(BB[i][0]),ngneg(BB[i][1]))
  V=ngadd(Z,ngneg(ring(lhs,rhs)))
  for j,(m,v) in enumerate(group):
   if i==j:continue
   if (l,v) not in cache:
    a,b=AA[i];u,w=BB[j]
    cache[l,v]=(ring(ngadd(a,ngneg(b)),u),ring(a,ngadd(u,w)))
   if (m,p) not in cache:
    a,b=AA[j];u,w=BB[i]
    cache[m,p]=(ring(ngadd(a,ngneg(b)),u),ring(a,ngadd(u,w)))
   V=ngadd(V,ngneg(cache[l,v][0]),ngneg(cache[m,p][1]))
  PP.append(V)
 return PP

def lift(n,all_offsets=False):
 G,f,D,S=schedule(n);q=G.q;n2=q*q
 A=B=None;X=G.add;F=G.sub;M=G.mul;I=G.inv
 exact=q<=81 and (not all_offsets or q<=9)
 if exact:
  import random
  R=random.Random(218)
  A,B=[[tuple(tuple(R.randint(-4,4)for _ in range(4))for t in range(2))
        for _ in range(n2)]for a in range(2)]
  assert nmul(A[0][0],B[0][0])!=nmul(B[0][0],A[0][0])
  cache={};outputs=set()
 qs=bytearray(q*q);quotient=[];corr_idx=set()
 half=I(2)
 d=G.neg(half) # exactly -1/2 for norm-one s and lambda=±1
 for t,s in D.items():
  pset=set()
  for a in range(q):
   if a in pset:continue
   AA=(a,X(a,s),F(a,s));XX=tuple(X(f[v],t)for v in AA)
   coef=M(f[s],I(s));shift=F(XX[0],M(coef,a))
   assert len(set(AA))==3
   assert all(x==X(M(coef,b),shift)for b,x in zip(AA,XX,strict=True))
   for b,x in zip(AA,XX,strict=True):
    k=b*q+x;assert not qs[k];qs[k]=1
   for i,j in product(range(3),repeat=2):
    if i!=j:
     assert M(M(coef,half),M(F(AA[j],AA[i]),F(AA[j],AA[i])))==d
     assert F(XX[j],f[AA[i]]) in S
     corr_idx.add((AA[i],XX[j]))
   pset.update(AA)
   quotient.append((AA,XX,coef,shift))
  assert len(pset)==q
 assert sum(qs)==q*q and len(quotient)*3==q*q
 ranges=range(q)if all_offsets else (0,)
 lhs_count=n2*len(S)
 assert len(corr_idx)<=q*len(S)
 expected_banks=len(corr_idx)*q*len(ranges)
 if exact:
  for tau in ranges:
   for AA,XX,coef,sh in quotient:
    for m in range(q):
     BB=tuple(F(F(m,M(sh,a)),M(M(coef,half),M(a,a)))for a in AA)
     YY=tuple(X(X(M(a,x),b),tau)for a,b,x in zip(AA,BB,XX,strict=True))
     grp=[(a*q+b,x*q+y) for a,b,x,y in zip(AA,BB,XX,YY,strict=True)]
     assert all(x not in outputs for x in grp)
     for i,j in product(range(3),repeat=2):
      if i==j:
       assert F(F(YY[j],M(AA[i],XX[j])),BB[i])==tau
      else:
       assert F(F(YY[j],M(AA[i],XX[j])),BB[i])==X(tau,d)
       assert F(XX[j],f[AA[i]])in S
     outputs.update(grp)
     for (i,j),v in zip(grp,evaluate(nmul,A,B,cache,grp),strict=True):
      assert v==ngadd(nmul(A[i][0],B[j][0]),nmul(A[i][1],B[j][1]))
  assert len(outputs)==q**3*len(ranges) and len(cache)==expected_banks
  if all_offsets:assert len(outputs)==n2*n2
 products=4*len(quotient)*q*len(ranges)+2*expected_banks
 return dict(q=q,k=3,dense=all_offsets,bank_type_count=len(S),quotient_checked=q*q,
             noncommutative_outputs=q**3*len(ranges)if exact else 0,
             cross_quotient_pairs=len(corr_idx),pool_of_cross_pairs_bound=lhs_count*len(ranges),
             private_products=4*len(quotient)*q*len(ranges),correction_bank_size=expected_banks,
             total_products=products,
             old_mask_products=(2*q**3-(q**3-q*q)//6)if not all_offsets else None)

def dense_independent(m):
 # Independent dense-only two-axis grid F_3^m x F_3^m (additive labels).
 import random
 G=GF(m);R=G.q;n=R*R
 rng=random.Random(949)
 A,B=[[tuple(tuple(rng.randrange(-3,4)for _ in range(4))for j in range(2))
       for _ in range(n)]for _ in range(2)]
 def add(v,w):
  a,b=divmod(v,R);x,y=divmod(w,R)
  return G.add(a,x)*R+G.add(b,y)
 def neg(v):
  a,b=divmod(v,R)
  return G.neg(a)*R+G.neg(b)
 cache={};seen=set();private=0
 for t in range(n):
  a,b=divmod(t,R);s=G.neg(a)*R+b
  if not s:s=1
  assert all(t0//R==0 or t0%R==0 for t0 in (add(t,s),add(t,neg(s))))
  left=set()
  for a in range(n):
   if a in left:continue
   V=(a,add(a,s),add(a,neg(s)));left.update(V)
   Z=[(v,add(v,t))for v in V];private+=4
   assert not seen.intersection(Z);seen.update(Z)
   for i,j in product(range(3),repeat=2):
    if i!=j:
     d=add(Z[j][1],neg(Z[i][0]));assert d//R==0 or d%R==0
   for (i,j),v in zip(Z,evaluate(nmul,A,B,cache,Z),strict=True):
    assert v==ngadd(nmul(A[i][0],B[j][0]),nmul(A[i][1],B[j][1]))
 assert len(seen)==n*n and private==4*n*n//3
 assert len(cache)<=n*(2*R-1)
 products=private+2*len(cache);old=(3*n*n+n+1)//2
 return dict(size=n,checked_outputs=len(seen),private_products=private,bank_size=len(cache),
             products=products,hopcroft_kerr=old,savings=old-products)

def main():
 R={'local_coefficients':{k:exact_local(k)for k in (3,9,27)},'affine':[]}
 for n in (2,4,6):
  z=lift(n);print(z,flush=True);R['affine'].append(z)
 R['dense_translated']=lift(2,True);print(R['dense_translated'],flush=True)
 R['dense_grid']=[dense_independent(m)for m in (1,3)];print(R['dense_grid'],flush=True)
 (HERE/'MULTI-DIAGONAL-EXACT-REPLAY.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
