"""Exact dyad and infinitesimal gauge-rigidity checks on the public 3x3x9/r63 sources."""
from pathlib import Path
from itertools import product
import json,time,sys
from flint import nmod_mat,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p

def cert(q,T,prime,jac=True):
 d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=n0*n;V=d[0]*d[1]*d[2]
 src=[[[(i,int(w.numerator)*pow(int(w.denominator),-1,prime)%prime)for i,w in enumerate(S.entries())if w]for S in t]for t in T]
 @staticmethod
 def ix(i,k,l):return (i*d[1]+k)*d[2]+l
 # Rank upper bound is number of columns; full modular rank certifies exact independence.
 pr=[]
 for j in range(3):
    axes=[k for k in range(3)if k!=j];u,v=axes
    A=nmod_mat(d[u]*d[v],n,prime)
    for k,W in enumerate(src):
       for (a,x),(b,y) in product(W[u],W[v]):A[a*d[v]+b,k]=x*y%prime
    pr.append(A.rank())
 if not jac:return dict(prime=prime,pairs=pr)
 O=[0,d[0],d[0]+d[1]]
 A=nmod_mat(V,N,prime);over=0
 for h,W in enumerate(src):
  for j in range(3):
    u,v=[k for k in range(3)if k!=j];a0=n0*h+O[j]
    for (a,x),(b,y) in product(W[u],W[v]):
       if not x or not y:continue
       z=[0,0,0];z[u]=a;z[v]=b;c=(x*y)%prime
       for j0 in range(d[j]):
          z[j]=j0;A[ix(*z),a0+j0]=c
       over+=d[j]
 # Sparse columns of global GL(P)xGL(Q)xGL(R) action and separate term rescalings.
 Z=[]
 for j,d0 in enumerate(q):
    for u,v in product(range(d0),repeat=2):
      J={}
      for h,W in enumerate(src):
       k=(j-1)%3;q0=q[(j+1)%3]
       for a,x in W[j]:
        if a//q0==v:J[n0*h+O[j]+u*q0+a%q0]=x
       for a,x in W[k]:
        if a%d0==u:J[n0*h+O[k]+a//d0*d0+v]=-x
      Z.append(J)
 for h,W in enumerate(src):
   for j in range(2):Z.append({**{n0*h+O[j]+a:x for a,x in W[j]},**{n0*h+O[2]+a:-x for a,x in W[2]}})
 Q=nmod_mat(N,len(Z),prime)
 for z,J in enumerate(Z):
    for i,x in J.items():Q[i,z]=x%prime
 # Gauge columns are exact rational kernel vectors by Leibniz and telescoping; verify
 # at this prime as well. Keep the two ranks separate in the certificate.
 H=A*Q;assert not H or not any(H.entries())
 g=Q.rank();j=A.rank();assert g+j<=N
 return dict(prime=prime,pairs=pr,jacobian_nonzeros=over,jacobian_rank=j,tangent_dimension_upper=N-j,gauge_dimension_lower=g,possible_excess=N-j-g,variables=N,target_size=V,gauge_generators=len(Z))

def run(jac):
 root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
 R=[];seen=set();t=time.perf_counter()
 for f in sorted(root.glob('*/3x3x9_m63*.json')):
     try:q,V=exported(f)
     except (AssertionError,ValueError,TypeError,KeyError):continue
     sig=tuple((str(w),tuple(tuple(z)for z in U))for w,U in V)
     if sig in seen:continue
     seen.add(sig);T=unpack(q,V)
     if not check_q(q,T):continue
     a=dict(source=str(f.relative_to(root)),shape=q,exact_Brent=(q[0]*q[1]*q[2])**2,modular=[])
     for prime in ((251,65521)if jac else (65521,)):
       q0=cert(q,T,prime,jac);a['modular'].append(q0);print(f.name,q0,'sec',time.perf_counter()-t,flush=True)
     R.append(a)
     (p/('F190-3x3x9-R63-TANGENT-GAUGE-CERTIFICATE.json' if jac else 'F190-3x3x9-R63-PAIR-CERTIFICATE.json')).write_text(json.dumps(dict(records=R,scope='Full nonzero modular pair ranks prove exact rational dyad independence. For tangent rank, lower bound on rational Jacobian rank from modular rank and lower bound on its exact gauge directions from independent rational isotropy/rescaling generators. Equality certifies no extra first-order directions modulo gauge, not a global rank lower.',seconds=time.perf_counter()-t),indent=2)+chr(10))
if __name__=='__main__':run('tangent' in sys.argv)
