#!/usr/bin/env python3
"""Census exact finite special points of the fixed-32 rank-two arc."""
from pathlib import Path
from itertools import product,combinations
from math import lcm
import hashlib,json,numpy as np
from flint import fmpq,fmpq_poly,fmpz_poly,nmod_mat
from verify_D873_DPS48_full_tangent import raw
from verify_D858_fixed_output_dps_arc import det

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 D=[];H=[{}for _ in range(3)]
 for A in z['factors']:
  a=A['axis'];D.append(fmpq_poly(list(map(fmpq,A['denominator']))))
  H[a][A['slot']]=[fmpq_poly(list(map(fmpq,q)))for q in A['numerators']]
 T,_,_=raw()
 for a in range(3):
  for i in range(32):H[a][i]=[fmpq_poly([int(v)])for v in T[i,a]]
 p0=1009
 D0=fmpz_poly([1])
 for e in z['representatives']:D0*=fmpq_poly(list(map(fmpq,e['denominator']))).numer()
 def primitive(A):
  g=fmpq_poly()
  for a in A:
   if a:g=g.gcd(a)
   if g==1:break
  assert g
  return [a//g for a in A]
 G=[]
 for a in range(3):
  R=[]
  for i in range(48):
   P0=primitive(H[a][i]);d=lcm(*(int(v.denominator)for f in P0 for v in f.coeffs()))
   R.append([(d*p).numer()for p in P0])
  G.append(R)
 def strip(g):
  if not g:return g
  while True:
   d=g.gcd(D0)
   if d.degree()<=0:return g
   g,rem=divmod(g,d);assert not rem
 all_pairs=[]
 for a,A in enumerate(G):
  seen=[]
  for i,j in combinations(range(48),2):
   g=fmpz_poly()
   for h,k in combinations(range(16),2):
    x=A[i][h]*A[j][k]-A[i][k]*A[j][h]
    if x:g=g.gcd(strip(x))
    if g.degree()==0:break
   if g.degree()!=0:seen.append([i,j,[int(x)for x in g.coeffs()]])
  all_pairs.append(seen);print('collisions',a,len(seen),seen[:10],flush=True)
 pair=[]
 for a,b in [(0,1),(1,2),(2,0)]:
  A,B=G[a],G[b];R=[[A[i][k]*B[i][l]for i in range(48)]for k,l in product(range(16),repeat=2)]
  g=fmpz_poly();explicit=[]
  for t in (0,1,-1,2,-2,3,-3,5,-5,7,9,13,19,23,41):
   if not D0(t):continue
   Z=np.array([[int(v(t))%p0 for v in row]for row in R],np.int64).T
   X,r=nmod_mat(48,256,Z.reshape(-1).tolist(),p0).rref()
   if r<48:continue
   I=[next(i for i in range(256)if X[k,i])for k in range(48)]
   d=det([R[i]for i in I]);assert d and int(d(t))%p0
   g=g.gcd(strip(d));explicit.append([t,I,int(d.degree())]);print('span',a,b,t,'gcd-degree',g.degree(),flush=True)
   if g.degree()==0:break
  pair.append(dict(axes=[a,b],selected=explicit,remaining=[int(v)for v in g.coeffs()]))
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),quotient_collisions=all_pairs,paired_spans=pair)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D903-DPS48-core-special-points.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
