#!/usr/bin/env python3
"""High-precision mixed-rank-profile core probe; not a certificate unless algebraically completed."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations,permutations
from flint import fmpq as Q,arb,arb_mat,ctx
from verify_D873_DPS48_full_tangent import raw
from scout_D935_DPS48_short_palette_kernel import prepare
from time import perf_counter

def setup():
  Y,_,D,_,_,_,_=prepare()
  return Y,D
def build(Y,D,scale):
  P=[(Q(1,scale),Q(2,scale)),(Q(-2,scale),Q(3,scale)),(Q(5,scale),Q(-4,scale))]
  def value(f,m):return sum(c*m[0]**i*m[1]**j for (i,j),c in f.to_dict().items())
  X=np.empty((3,33,4,4),object)
  for a in range(3):
   d=value(D[a],P[a]);assert d
   for k,f in enumerate(Y[a].flat):X[a].flat[k]=value(f,P[a])/d
  X[0,1:]*=-1
  Z=np.einsum('hij,hkl,hmn->ilknmj',*X).reshape(-1)
  sc=int(np.prod(raw()[1]))
  return [arb(u*sc)for u in Z]+[arb(0)]*768
def eqs():
 x=[]
 for i,j,k in product(range(16),repeat=3):
   x.append([((48*h+i,48*h+16+j,48*h+32+k),1)for h in range(16)])
 for i,a,s,t in product(range(16),range(3),combinations(range(4),3),combinations(range(4),3)):
   k=48*i+16*a
   x.append([(tuple(k+4*s[j]+t[p[j]]for j in range(3)),(-1)**sum(p[j]>p[l]for j,l in combinations(range(3),2)))for p in permutations(range(3))])
 assert len(x)==4864
 return x
def main(argv):
  ctx.prec=argv.bits
  T,ds,_=raw();T=T[32:]
  E=json.loads(Path('verify-D896-fixed-rank-two-core-jets.json').read_bytes())
  rows,cols=E['selected_equations'],E['selected_analytical_solve_cols']
  I={k:j for j,k in enumerate(cols)};z=arb(0)
  V=eqs()
  Y,D=setup();B=build(Y,D,argv.scale)
  X=[arb(int(u))for u in T.reshape(-1)]
  U=V
  def failure(X,A,V):
   Z=[sum(s*X[i]*X[j]*X[k]for (i,j,k),s in U)-a for a,U in zip(A,V)]
   return Z,max(float(abs(x))for x in Z)
  d=E['parameter_coord']
  # Exact multivariate fourth-order Taylor predictor in this same normalized chart.
  P0=json.loads(Path('verify-D943-DPS48-all-seven-profile-jets-order4.json').read_bytes())['normalized_core_jets']
  theta=[Q(v,argv.scale)for v in [1,2,-2,3,5,-4,argv.extra]]
  X=[arb(0)for i in X]
  import math
  for m,d0,V0 in P0:
   a=math.prod(x**k for x,k in zip(theta,m))/d0
   for i,v in V0:X[i]+=arb(a*v)
  for k in range(argv.steps):
   R,e=failure(X,B,U);print('iteration',k,e,flush=True)
   if e<10**(-min(100,argv.bits//5)):break
   tt=perf_counter()
   J=[]
   for r in rows:
    H=[z]*735
    for (i,j,k),s in U[r]:
     if i in I:H[I[i]]=H[I[i]]+s*X[j]*X[k]
     if j in I:H[I[j]]=H[I[j]]+s*X[i]*X[k]
     if k in I:H[I[k]]=H[I[k]]+s*X[i]*X[j]
    J.extend(H)
   M=arb_mat(735,735,J)
   v=M.solve(arb_mat(735,1,[-R[r] for r in rows]),algorithm='approx')
   print('solve sec',perf_counter()-tt,flush=True)
   for i,j in enumerate(cols):X[j]=(X[j]+v[i,0]).mid()
  R,e=failure(X,B,U);print('final max all 4864',e,flush=True)
  def dec(x):return x.str(argv.bits//3-6,radius=False)
  O=dict(relative_scale=argv.scale,free_delta_numerator=argv.extra,precision_bits=argv.bits,
      raw_ds=ds,max_absolute_all_Brent_and_rank_error=e,raw_factors=list(map(dec,X)))
  f=Path('scout-D1006-DPS48-mixed-completion-scale'+str(argv.scale)+'-extra'+str(argv.extra)+'.json')
  f.write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':
 import argparse
 P=argparse.ArgumentParser()
 P.add_argument('--scale',type=int,default=128);P.add_argument('--extra',type=int,default=3)
 P.add_argument('--bits',type=int,default=420);P.add_argument('--steps',type=int,default=14)
 main(P.parse_args())
