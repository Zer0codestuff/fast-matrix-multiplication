"""Small algebraic degree and coefficient-height scout for six-independent native rank16 lifts."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,lcm
from collections import Counter
import json
from flint import fmpz_mat, fmpz_poly, fmpq as F, fmpq_poly
p=Path(__file__).parent
import sys
prime=int(sys.argv[1])if len(sys.argv)>1 else 101
D=json.loads((p/f'scout_F472_rank16_simultaneous_p{prime}.json').read_text())
def short(U,M):
 n=len(U);L=[[M]+[0]*n]
 for i,v in enumerate(U):
  L.append([int(-v%M)]+[int(i==j)for j in range(n)])
 A=fmpz_mat(L).lll()
 R=[tuple(int(A[i,j])for j in range(n+1))for i in range(n+1)]
 return sorted(R,key=lambda v:sum(x*x for x in v))
def rel(x,M,dmax=6,bits=60):
 for n in range(1,dmax+1):
  E=[pow(x,i,M)for i in range(1,n+1)]
  for R in short(E,M):
   if not R[-1]or max(abs(v).bit_length()for v in R)>bits:continue
   g=gcd(*R);R=tuple(t//g for t in R)
   assert sum(a*pow(x,i,M)for i,a in enumerate(R))%M==0
   A=fmpz_poly(list(R))
   c,P=A.factor()
   for S,h in P:
    if int(S(x))%M==0:return list(map(int,S.coeffs()))
 return None
def genrel(x,y,M,d,bits=60):
 E=[pow(y,i,M)for i in range(1,d)]+[x]
 for R in short(E,M):
  if not R[-1]or max(abs(v).bit_length()for v in R)>bits:continue
  assert (sum(a*pow(y,i,M)for i,a in enumerate(R[:-1]))+R[-1]*x)%M==0
  return [Q(-v,R[-1])for v in R[:-1]]
 return None
Y=[]
for a in D:
 if 'raw'not in a['test']:continue
 X=list(map(int,a['test']['raw']));M=int(a['test']['word_modulus'])
 assert M>0
 C=[rel(x,M)for x in X]
 print(a['u'],'degrees',Counter(None if r is None else len(r)-1 for r in C),'distinct polynomials',len({tuple(z)for z in C if z}),flush=True)
 for j,(x,z) in enumerate(zip(X,C)):
  if z is None or len(z)<=2:continue
  A=[genrel(y,x,M,len(z)-1)for y in X]
  n=sum(q is None for q in A)
  if n==0:
   print('single generator',j,z,'max rational height bit',max(max(abs(x.numerator).bit_length(),x.denominator.bit_length())for u in A for x in u),flush=True)
   Y.append(dict(u=a['u'],generator=j,poly=z,coordinates=A,vars=a['variables'],pivots=a['pivots']))
   break
  if j%13==0:print('attempt generator',j,'missing',n,flush=True)
 else:print('no single generator discovered',flush=True)
(p/f'scout_F473_rank16_algebraic_p{prime}.json').write_text(json.dumps(Y,default=str,separators=(',',':'))+'\n')
