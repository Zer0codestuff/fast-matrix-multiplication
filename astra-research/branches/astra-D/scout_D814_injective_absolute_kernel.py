#!/usr/bin/env python3
"""Numerical scouts only: use a Schur certificate to bound the nonnegative tensor norm."""
import numpy as np
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('../astra-F/f303-replay').resolve()))
import check_macro_operator as R
from scipy.optimize import minimize
from itertools import product
from time import perf_counter
def run(T):
 E=np.array(R.kernel(T),dtype=float)
 # I x J x K, interchangeable in the injective norm.
 best=None
 for P in [(0,1,2),(1,0,2),(2,0,1),(0,2,1),(1,2,0),(2,1,0)]:
  F=E.transpose(P)
  q=len(F)
  # G_kl bundles inner products of branches in quotient vector y.
  Z=np.einsum('kij,lih->kljh',F,F)
  Z=(Z+Z.transpose(0,1,3,2))/2
  def hull(u):
   v=np.exp(np.r_[u,0.0])
   B=np.einsum('klij,l->kij',Z,v)/v[:,None,None]
   return np.linalg.eigvalsh(B)[:,-1]
  def target(u):return np.max(hull(u))
  u0=np.zeros(q-1)
  sol=minimize(target,u0,method='Nelder-Mead',options=dict(maxiter=12000,xatol=1e-10,fatol=1e-10))
  ws=np.exp(np.r_[sol.x,0.0])
  sol2=minimize(lambda x:x[-1],np.r_[sol.x,sol.fun],
       constraints=[dict(type='ineq',fun=lambda x:x[-1]-hull(x[:-1]))],method='SLSQP',
       options=dict(maxiter=500,ftol=1e-12))
  ws2=np.exp(np.r_[sol2.x[:-1],0.])
  print(P,target(u0)**.5,sol.fun**.5,target(sol2.x[:-1])**.5,ws2.round(7).tolist(),flush=True)
  m=(target(sol2.x[:-1])**.5,P,ws2)
  if best is None or m[0]<best[0]:best=m
 for k in range(24):
  y=np.random.default_rng(k).random(q);y/=np.linalg.norm(y)
  z=np.random.default_rng(~k&1023).random(q);z/=np.linalg.norm(z)
  for _ in range(130):
   x=np.einsum('kij,k,j->i',E,z,y);x/=np.linalg.norm(x)
   y=np.einsum('kij,k,i->j',E,z,x);y/=np.linalg.norm(y)
   z=np.einsum('kij,i,j->k',E,x,y);v=np.linalg.norm(z);z/=v
  if k==0 or v>bestval:bestval=v;case=(x,y,z)
 print('best Schur',best[0],best[1],'lower',bestval,'flattening',np.linalg.norm(E.reshape(q,-1),2),flush=True)
 return dict(schur=best[0],P=best[1],u=list(best[2]),numeric_lower=float(bestval),stationary=[list(v)for v in case])
def main():
 seed=list(zip(R.U,R.V,R.C));gs=(0,3,2,3,2,1,1)
 macro=[tuple(R.kron(x,y) for x,y in zip(s,R.state(t,g))) for s,g in zip(seed,gs) for t in seed]
 import json
 a=run(seed);b=run(macro)
 Path('scout-D814-injective-absolute-kernel.json').write_text(json.dumps([a,b],indent=2)+'\n')
if __name__=='__main__':main()
