"""Small exact global matrix-product gauge moves and matched signed-CSE descent."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import json,time,sys
from F208_local_GL2_arithmetic_deformations import get,scores,witness
from F175_r45_independent_receiver_atlas import p

def shear(T,d,axis,u,v,c):
  b=(axis-1)%3;d0=d[axis];d1=d[(axis+1)%3];d2=d[b]
  W=[]
  for U in T:
    S=list(U);A=U[axis][:];B=U[b][:]
    for i in range(d1):A[u*d1+i]+=c*A[v*d1+i]
    for i in range(d2):B[i*d0+v]-=c*B[i*d0+u]
    S[axis]=A;S[b]=B;W.append(S)
  return W

def run(name,depth,tag=""):
  d,T=get(name);old,_,_=scores(T);tt=time.perf_counter();print('base',old,flush=True)
  cands=[(i,u,v,t)for i,n in enumerate(d)for u,v in product(range(n),repeat=2)if u!=v for t in (-2,-1,1,2)]
  best=old;R=[];used=set()
  for k in range(depth):
    next0=None;v0=best;tested=0
    for ax,u,v,t in cands:
      if k and (ax,u,v,-t)==R[-1].get('move'):continue
      X=shear(T,d,ax,u,v,t);z,a,b=scores(X);tested+=1
      if (sum(z),z)>=(sum(v0),v0):continue
      v0=z;next0=(X,dict(move=(ax,u,v,t),cost=z,naive=a,scales=b))
    if next0 is None:
       print('no descent',k,'tested',tested,flush=True);break
    T,a=next0;best=v0;f=f'2x8x5_m63_Q_F234-global-arith-{v0[0]}-{v0[1]}{tag}.txt.gz';a['archive']=f;a['raw_sha']=witness(T,d,f);R.append(a);print(a,flush=True)
  (p/f'F234-2x8x5-GLOBAL-ARITHMETIC-DESCENT{tag}.json').write_text(json.dumps(dict(records=R,source=name,baseline=old,best=best,seconds=time.perf_counter()-tt,scope='Same signed shared-pair arithmetic ledger; elementary exact matrix-product isotropy moves (coupled adjacent legs). No global circuit claim.'),indent=2)+chr(10));print('final',old,best,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 4,sys.argv[3]if len(sys.argv)>3 else "")
