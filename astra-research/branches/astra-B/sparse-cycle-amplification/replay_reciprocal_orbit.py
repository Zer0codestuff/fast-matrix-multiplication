"""Exact finite-group tiling, quotient partition, and ordered circuit replay."""
from itertools import product
from collections import Counter
from pathlib import Path
import json
from replay_exact_shared_error import GF, expand

HERE=Path(__file__).parent
S=[
 ((-1,1,1,0),(0,1,1,-1),(1,0,1)),
 ((-1,0,1,0),(-1,-1,-1,1),(1,0,0)),
 ((1,-1,-1,-1),(0,1,0,-1),(0,0,1)),
 ((0,0,1,0),(1,0,0,0),(1,1,0)),
 ((0,0,0,1),(0,1,0,0),(0,1,1)),
]
F=[
 ((0,1,0,0),(0,0,1,-1),(-1,0,0)),
 ((1,-1,0,0),(0,0,1,0),(0,0,1)),
]
I=(1,0,0,1);M=(0,1,2,1);N=(1,0,2,1)
E=tuple(g for g in product(range(3),repeat=4) if (g[0]*g[3]-g[1]*g[2])%3==1)
H=tuple(g for g in E if g in (I,(2,0,0,2)) or (g[0]+g[3])%3==0)
def mm(X,Y):
 return tuple(sum(X[2*i+k]*Y[2*k+j] for k in range(2))%3
              for i,j in product(range(2),repeat=2))
def finite():
 assert len(E)==24 and len(H)==8
 assert {mm(g,h) for g,h in product(H,repeat=2)}==set(H)
 T=tuple((h,mm(M,h),mm(N,h)) for h in H)
 assert len({g for t in T for g in t})==24 and {g for t in T for g in t}==set(E)
 expected={(2*i+j,2*k+j,l):1 for l,(i,k)in enumerate(((0,0),(1,0),(1,1)))for j in range(2)}
 assert expand(S+F)==expected
 assert all(x in (-1,0,1) for t in S+F for v in t for x in v)
 return T

def apply(G,T,p):
 a,b,c,d=T;u,v=p
 def sc(x,t):return (0,x,G.neg(x))[t]
 return G.add(sc(u,a),sc(v,b)),G.add(sc(u,c),sc(v,d))

def quotient(G,tiles):
 q=G.q; Seen=bytearray(q*q);P=[];orbits=0
 for u,v in product(range(1,q),repeat=2):
  if v in (u,G.neg(u)) or Seen[u*q+v]:continue
  p=(u,v);orbits+=1
  for t in tiles:
   (C,A),(A1,X),(C1,X1)=[apply(G,g,p) for g in t]
   assert A==A1 and C==C1 and X==X1==G.sub(A,C)
   for i,j in ((C,A),(A,X),(C,X)):
    assert i and j and j not in (i,G.neg(i)) and not Seen[i*q+j]
    Seen[i*q+j]=1
   c,a,x=(G.inv(i) for i in (C,A,X))
   assert x==G.mul(G.mul(a,c),G.inv(G.sub(c,a)))
   P.append((a,c,x))
 assert sum(Seen)==(q-1)*(q-3)==24*orbits==3*len(P)
 for i,j in product(range(q),repeat=2):
  assert bool(Seen[i*q+j])==bool(i and j and j not in (i,G.neg(i)))
 return P,orbits

def signed(coeff,V):
 return tuple(sum(c*v[j] for c,v in zip(coeff,V,strict=True)) for j in range(4))
def nmul(X,Y):
 return tuple(sum(X[2*i+k]*Y[2*k+j] for k in range(2))
              for i,j in product(range(2),repeat=2))

def replay(G,tiles):
 q=G.q
 Q,norbits=quotient(G,tiles)
 counts=Counter(a for a,_,_ in Q)
 assert all(counts[a]==(q-3)//3 for a in range(1,q))
 bank_slots=len(counts)*q
 assert bank_slots==(q*(q-1) if q>3 else 0)
 R=5*len(Q)*q+2*bank_slots+2*(q**3-3*len(Q)*q)
 upper=(5*q**3+10*q*q)//3-3*q
 old=2*q**3-(q**3-q*q)//6
 assert R<=upper
 physical=q<=81; ring=q<=27
 if physical:
  Seen=bytearray(q**3)
  all_slices=set()
  A=B=None
  if ring:
   import random
   r=random.Random(2368)
   A,B=[[tuple(r.randint(-6,6) for _ in range(4)) for i in range(2*q*q)]for t in range(2)]
   assert nmul(A[0],B[0])!=nmul(B[0],A[0])
   Out={};corr={}
  for a,c,x in Q:
   for b in range(q):
    z=G.sub(b,G.mul(a,c));y=G.add(G.mul(a,x),b)
    assert a!=c and x!=a and y==G.add(G.mul(c,x),z) and b==G.add(G.mul(c,a),z)
    assert b!=G.add(G.mul(a,a),b)
    o0=(a*q+b)*q+x;o1=(c*q+z)*q+x;o2=(c*q+z)*q+a
    assert len({o0,o1,o2})==3 and not(Seen[o0] or Seen[o1] or Seen[o2])
    Seen[o0]=Seen[o1]=Seen[o2]=1
    all_slices.add((a,b))
    if ring:
     i=2*(a*q+b);j=2*(c*q+z);p=2*(x*q+y);r=2*(a*q+b)
     U=(*A[i:i+2],*A[j:j+2]);V=(*B[p:p+2],*B[r:r+2])
     key=(a,b)
     if key not in corr:
      corr[key]=[nmul(signed(X,U),signed(Y,V)) for X,Y,W in F]
     vals=[nmul(signed(X,U),signed(Y,V)) for X,Y,W in S]+corr[key]
     for k,o in enumerate((o0,o1,o2)):
      Out[o]=signed([T[2][k]for T in S+F],vals)
  assert len(all_slices)==bank_slots
  assert sum(Seen)==3*len(Q)*q
  for a,b,x in product(range(q),repeat=3):
   i=(a*q+b)*q+x
   assert bool(Seen[i])==bool(a and x and x not in (a,G.neg(a)))
   if ring:
    c=G.add(G.mul(a,x),b);u=2*(a*q+b);v=2*(x*q+c)
    y=signed((1,1),(nmul(A[u],B[v]),nmul(A[u+1],B[v+1])))
    if Seen[i]:assert Out[i]==y
    else:Out[i]=y
  if ring:assert len(Out)==q**3 and len(corr)==bank_slots
 return dict(q=q,orbits=norbits,quotient_paths=len(Q),lifted_paths=len(Q)*q,
  quotient_incidences_checked=q*q,full_physical_output_partition=physical,
  physical_outputs_checked=q**3 if physical else 0,
  explicit_noncommutative_output_checks=q**3 if ring else 0,
  shared_banks=bank_slots,paths_per_nonzero_slope_bank=(q-3)//3,algorithm_count=R,upper_bound=upper,
  pinned_isolated_cycle_count=old,control_difference=old-R,
  fallback_outputs=q**3-3*len(Q)*q)

def main():
 import sys
 T=finite();L=[]
 for n in map(int,sys.argv[1:] or [1,2,3,4,5]):
  U=replay(GF(n),T);print(U,flush=True);L.append(U)
 (HERE/'RECIPROCAL-ORBIT-EXACT-REPLAY.json').write_text(json.dumps(
  dict(subgroup=H,coset_tiles=T,local_ordered_coefficients=48,fixtures=L),indent=2)+'\n')
if __name__=='__main__':main()
