"""Bounded constructive search for a rank33 formula of a true four-anchor subtotal.
Numerical candidates never treated as exact. Single-threaded."""
import os
for v in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS','BLIS_NUM_THREADS'):os.environ[v]='1'
from pathlib import Path
import itertools as it,json,time
import numpy as np,scipy.linalg as la
from fmm_a1873_rank32_lost_line_homotopy_pilot import fit,tensor
from fmm_a1776_external_anchor_stopping_sets import frame

def main():
 S,I,E,V=frame()
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 hardest=[[109,113,143,144],[110,112,139,140],[135,136,137,138],[148,149,150,151]]
 q=[[6,29,64,86],[9,26,61,89]]
 drop=[134,147]
 D=json.load(open('FMM-A1974-four-anchor-independent-certificates-result.json'))['unclosed_supports'];R=[];incumbent=1.;out=[]
 rng=np.random.default_rng(1977);deadline=time.monotonic()+92
 # Each case receives a seed before second starts; prefer actual different topology.
 for round_no in range(3):
  for j,J in enumerate(q+hardest):
   if time.monotonic()>deadline:break
   assert J in D
   K=I+J
   order=(j%3,(j+1)%3,(j+2)%3)
   F=[];basis=[]
   for h in order:
    X=np.array([[float(S[i][h].get(k,0))for i in K]for k in range(36)])
    Q=la.orth(X);assert np.max(np.abs(X-Q@(Q.T@X)))<1e-10
    basis.append(Q);F.append(Q.T@X)
   b=K.index(drop[j])if j<2 and round_no==0 else K.index(J[(round_no+j)%4])
   G=[np.delete(x,b,axis=1)for x in F]
   A=[x/np.linalg.norm(x,axis=0)[None,:]for x in G[:2]]
   if round_no==2:A=[x+rng.normal(0,.035,size=x.shape)for x in A]
   T0=tensor(G);D0=F[0][:,b][:,None,None]*F[1][:,b][None,:,None]*F[2][:,b][None,None,:]
   log=[]
   for z in (.08,.28,.62,1.0):
    if time.monotonic()>deadline:break
    C0=T0+z*D0;p,q1,l,rho,w,steps=fit(C0,*A,steps=320 if z<1 else 650)
    A=[p,q1];log.append([z,rho,w,steps])
    if z==1.0 and rho<incumbent:
     incumbent=rho
     out=dict(I=J,drop=K[b],round=round_no,residual=rho,maxatom=w,order=order,
              physical=[(B@V).tolist()for B,V in zip(basis,[p,q1,l])])
    print(J,round_no,K[b],z,round(rho,12),round(w,5),steps,flush=True)
   R.append(dict(I=J,drop=K[b],restart=round_no,steps=log))
   if incumbent<1e-10:break
  if time.monotonic()>deadline or incumbent<1e-10:break
 with Path('FMM-A1977-four-anchor-constructive-continuation-result.json').open('x')as file:
  json.dump(dict(seconds=92,exact_claim=False,best=out,runs=R),file,indent=2)
if __name__=='__main__':main()
