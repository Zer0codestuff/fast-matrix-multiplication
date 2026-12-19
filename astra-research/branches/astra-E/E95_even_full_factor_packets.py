"""Global single-factor equality packets / exact matrix ranks."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction as F
from math import gcd
import json,sys,time
from scout_LITA_zero_diagonal_profiles import data
from five_cut_transport import construct,ROOT,labels
from sympy import Matrix
from flint import fmpq_mat
P=Path(__file__).parent
def run(n):
   U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None
   X=U._Lift(n);T=[tuple(R) for V in (U._triangles,U._ordinary_edges,U._boundary_edges,U._center) for R in V(X)]
   K=labels(n//2);assert len(K)==len(T)
   def norm(x):
      L=sorted(x.numerators.items());g=gcd(*(a for i,a in L));assert g
      if L[0][1]<0:g=-g
      return tuple((i,a//g)for i,a in L),F(g,x.denominator)
   T=[tuple(norm(x)for x in V)for V in T]
   G=defaultdict(list)
   for i,x in enumerate(T):G[x[0][0]].append(i)
   Js=Counter();out=[]
   for X,J in G.items():
      Js[len(J)]+=1
      if len(J)==1:continue
      A,B=[[T[i][k]for i in J]for k in (1,2)]
      if len(J)==2 and A[0][0]!=A[1][0] and B[0][0]!=B[1][0]:continue
      Q=[]
      for W in (A,B):
         m=defaultdict(int);D=[]
         for (V,w) in W:
            D.append(dict(V))
            for j in D[-1]:m[j]+=1
         R=fmpq_mat([[v.get(j,0)for j in m]for v in D])
         Q.append(R)
      u,v=Q
      z=[u.rank(),v.rank()]
      if min(z)==len(J):r=min(z)
      else:
         # Compress both spaces to independent columns before weighting dyad sum.
         out0=[]
         for k,W in zip((1,2),Q):
            _,cols=Matrix([[int(W[i,j])for j in range(W.ncols())]for i in range(W.nrows())]).rref()
            out0.append(fmpq_mat([[W[i,k]for k in cols]for i in range(W.nrows())]))
         R,S=out0;w=fmpq_mat([[str(T[i][0][1]*T[i][1][1]*T[i][2][1]) if i==j else 0 for j in J]for i in J])
         r=(R.transpose()*w*S).rank()
      if r<len(J):out.append(dict(tags=[K[i]for i in J],ids=J,span=z,rank=r))
   J=dict(n=n,total=len(T),factor_groups=Js,reducible=out)
   (P/f'E95-EVEN-FULL-FACTOR-PACKETS-{n}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='reducible' else len(v)for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
