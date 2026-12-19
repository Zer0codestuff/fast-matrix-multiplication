"""Lift the optimal binary-degenerate color plane to explicit rational projectors and measure actual rank."""
from pathlib import Path
from itertools import product,combinations
from functools import reduce
from operator import xor
import argparse,json,math,random
from fractions import Fraction
from flint import fmpq_mat
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,primitive
from fmm_a513_spectral_obstruction_collapsed_core_lift import cols
from fmm_a495_native_escape_depth_two_three_independent import rank

def mat(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def ey(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def transpose(A):return list(zip(*A))
def fr(X):return [[Fraction(v)for v in z]for z in X]
def flat(A):return [x for z in A for x in z]
def fromcols(A):return [[(A[j]>>i)&1 for j in range(len(A))]for i in range(len(A))]
def diag(idx):return [[int(i==j and i in idx)for j in range(8)]for i in range(8)]
def diff(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A):return [[c*x for x in a]for a in A]
def lift(P,i,j):
 return [P[a%8][b%8]if a//8==i and b//8==j else 0 for b,a in product(range(24),repeat=2)]
def raw_rank(L):return fmpq_mat([[str(Fraction(x))for x in r]for r in L]).rank()
def basis(L):
 M=fmpq_mat([[str(Fraction(x))for x in r]for r in L]);R,n=M.rref();return [[Fraction(str(R[i,j]))for j in range(R.ncols())]for i in range(n)]
def coords(P,B):
 piv=[next(i for i,x in enumerate(z)if x)for z in B];H=[]
 for X in P:
  x=list(X);
  for i,b in zip(piv,B):
   t=x[i]
   if t:x=[q-t*v for q,v in zip(x,b)]
  H.append(x)
 return H

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('low_color',type=Path);p.add_argument('out',type=Path);p.add_argument('--trials',type=int,default=128);a=p.parse_args();d=json.loads(a.low_color.read_bytes())['schemes'][0];assert d['certified_q_residue_lower_bound']==6;h=d['best_necessaries'][0];P,Q=[fromcols(cols(int(h[k],16)))for k in ('P','Q')];assert P==[[int(i in (1,2)and j in (0,4))for j in range(8)]for i in range(8)] and Q==[[int(i in (3,5)and j in (0,4))for j in range(8)]for i in range(8)];
 T=read_mpl(a.source);U=[];
 for v,_,w in T:
  A,B=primitive(v),primitive(w);U.append([x*y for y in B for x in A])
 G=basis(U);assert len(G)==55;resI=coords([lift(ey(8),i,j)for i,j in product(range(3),repeat=2)],G);assert not any(map(any,resI));Rs=[];rr=random.Random(514);best=100;
 for t in range(a.trials):
  y=[0,1,1,1,0,1,0,0];v=[1,0,0,0,1,0,0,0]
  if t:y=[j*rr.choice([-3,-1,1,3])for j in y];v=[j*rr.choice([-3,-1,1,3])for j in v];
  assert not sum(x*z for x,z in zip(y,v));X=[[r*s for s in v]for r in y];den=2 if t<32 else 2**(1+t%4);N=sc(Fraction(1,den),X);W=diff(ey(8),sc(-1,N));Wi=diff(ey(8),N);assert mat(W,Wi)==ey(8);
  A0={1,2,6,7};B0={3,5,6,7};
  if t%2:A0=A0^{6,7};A0|={6,7};
  A=mat(mat(W,diag(A0)),Wi);B=mat(mat(W,diag(B0)),Wi);assert mat(A,A)==A and mat(B,B)==B and mat(A,B)==mat(B,A) and raw_rank(A)==raw_rank(B)==4 and raw_rank(mat(A,B))==2;
  A2=coords([lift(A,i,j)for i,j in product(range(3),repeat=2)],G);B2=coords([lift(B,i,j)for i,j in product(range(3),repeat=2)],G);r=raw_rank(A2+B2);assert r>=6;
  z=dict(denominator=den,left=y,right=v,quotient_rank=r,t=t);Rs.append(z);
  if r<best:
   best=r;z.update(P=[str(x)for x in flat(A)],Q=[str(x)for x in flat(B)]);print('new',z,flush=True)
  if r==6:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),limit=str(a.low_color),results=Rs,best=best,scope='Construct exact rational commuting rank-four projectors with joint eigenspaces of dimension two whose saturated reduction is the rank-six binary nilpotent limit. Verify actual quotient rank over Q by FLINT. A failure to achieve a binary lower bound is scope only these explicit frame lifts.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
