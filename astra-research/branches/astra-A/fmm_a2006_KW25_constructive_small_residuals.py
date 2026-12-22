"""Numerical discovery only as a screen; any candidate must reconstruct
rational opposite dyads and verify exact residual/full Brent."""
import os
for v in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS','BLIS_NUM_THREADS'):os.environ[v]='1'
from pathlib import Path
import itertools as it,json,time
from fractions import Fraction as Q
import numpy as np
from fmm_a1873_rank32_lost_line_homotopy_pilot import fit,tensor as tens
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1237_portal_native_shears import add,dump_tape,brent

def reconstruct(U,V,T,B,o):
 X=[];n=U.shape[1]
 for denominator in (2,3,4,6,8,12,24,64,127):
  D=[]
  for u in (U,V):
   K=[]
   for j in range(n):
    w=u[:,j];w=w/w[np.argmax(np.abs(w))]
    K.append({i:z for i,q in enumerate(w)if(z:=Q(float(q)).limit_denominator(denominator))})
   D.append(K)
  bank=[outer(a,b)for a,b in zip(*D)];P=pivots(bank)
  C={}
  for (i,j,k),v in T.items():C.setdefault(k,{})[36*i+j]=v
  if any(residue(W,P)for W in C.values()):continue
  C0=[{}for _ in range(n)]
  for i,t in C.items():
   r=coordinate_target(bank,t);assert r is not None
   for j,v in r.items():C0[j][i]=v
  F=[]
  for a,b,c in zip(*D,C0):
   if not all((a,b,c)):continue
   L=[None]*3
   for h,w in zip(o,[a,b,c]):
    z={}
    for i,x in w.items():add(z,B[h][i],x)
    L[h]=z
   F.append(L)
  return F,denominator
 return None,None
def main():
 S,*_=frame();Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'))
 K=[[[decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 G=[];O=[];rng=np.random.default_rng(2006);start=time.monotonic();deadline=start+80;incumbent=1.;out0=None
 for row in A['cases']:
  if row['lower']!=24:continue
  j,U=max(enumerate(row['actual']),key=lambda z:len(z[1]['walk']))
  G.append((len(U['groups'][0]),row['extra'],j,U))
 G.sort()
 for round in range(3):
  for r,J,u,U in G:
   if time.monotonic()>deadline or incumbent<1e-11:break
   S0=K[u]+[S[i]for i in J];I=U['groups'][0];F=[S0[i]for i in I];T=tensor(F)
   W,d=compact(T);M=marginal_pivots(T)
   B=[]
   for h in range(3):
    R=list(pivots(t[h]for t in F).values())
    X=[dict((j,w[q])for j,q in enumerate(M[h])if q in w)for w in R]
    Y=[]
    for i in range(len(M[h])):
     U0=coordinate_target(X,{i:Q(1)});assert U0
     w={}
     for j,c in U0.items():add(w,R[j],c)
     Y.append(w)
    B.append(Y)
   F0=[np.asarray([[float(t[h].get(k,0))for t in F]for k in M[h]])for h in range(3)]
   o=[round%3,(round+1)%3,(round+2)%3];P=[F0[h]for h in o]
   drop=(round+J[0]+J[1])%r
   Q0=[np.delete(x,drop,axis=1)for x in P]
   A=[x/np.linalg.norm(x,axis=0)[None,:]for x in Q0[:2]]
   if round==2:A=[x+rng.normal(0,.015,size=x.shape)for x in A]
   T0=tens(Q0);Q1=P[0][:,drop,None,None]*P[1][None,:,drop,None]*P[2][None,None,:,drop]
   log=[]
   for z in (.14,.5,1.0):
    if time.monotonic()>deadline:break
    B0,C0,D0,e,f,k=fit(T0+z*Q1,*A,steps=400 if z<1 else 900)
    A=[B0,C0];log.append([z,e,f,k])
    if z==1.0:
     print(J,'chart',u,'r',r,'d',d,'drop',drop,'relative',e,'mag',f,flush=True)
     if e<incumbent:incumbent=e;out0=[J,u,r,d,drop,e,f]
     if e<1e-7:
      W0={tuple(k[h]for h in o):v for k,v in W.items()}
      V,n=reconstruct(B0,C0,W0,B,o)
      if V is not None:
       assert tensor(V)==T
       W0=[v for i,v in enumerate(S0)if i not in set(I)]+V
       exact=[f for j,f in enumerate(S)if j not in set(Z['moved_old']+J)]+W0
       assert len(exact)<=152 and brent(exact)==46656
       dump_tape(f'FMM-A2006-KW-exact-six-square-r{len(exact)}.json',exact,dict(I=J,rq=n,rows=46656))
       print('EXACT RANK',len(exact),flush=True);return
   O.append(dict(I=J,chart=u,r=r,drop=drop,history=log))
  if time.monotonic()>deadline:break
 with Path('FMM-A2006-KW25-small-residual-discovery-result.json').open('x')as file:json.dump(dict(best=out0,all=O),file,indent=2)
if __name__=='__main__':main()
