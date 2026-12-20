"""Re-search exact stock leaf gauges using the stronger signed/doubled implementation budget."""
from itertools import product,combinations
from pathlib import Path
import json,time,sys
from F208_local_GL2_arithmetic_deformations import get,scores,witness
from F218_mixed_local_global_arithmetic_beam import neigh
from F206_rational_pencil_arithmetic_optimizer import arith
from F211_verify_stochastic_signed_cse import run as compiler
from F175_r45_independent_receiver_atlas import p

def pure(T):
 a,b,c=zip(*T,strict=True);ad,s,O=arith(a,b,c)
 return O if all(abs(w)in(1,2)for R in O for L in R for i,w in L)else None
def price(O,q,cap):
  R=[];ns=[q[0]*q[1],q[1]*q[2],63]
  for U,n in zip(O,ns,strict=True):
     W=sorted({i for L in U for i,w in L if abs(w)==2});D={i:n+j for j,i in enumerate(W)}
     V=[[(i if abs(w)==1 else D[i],int(w>0)-int(w<0))for i,w in L]for L in U]
     X=compiler(V,n+len(W),cap);R.append(X['verified_adds']+len(W))
  return sum(R),R
def run(file,tag,cap,width,depth):
  tt=time.perf_counter();q,T=get(file);O=pure(T);assert O;old=price(O,q,cap);best=old;D=[];f=Path(file).name
  print('initial',file,old,flush=True)
  for rd in range(depth):
    st=scores(T)[0];C=[]
    for move,U in neigh(T,q):
       v0=scores(U)[0]
       if sum(v0)>sum(st)+3:continue
       O0=pure(U)
       if O0 is not None:C.append((sum(v0),str(move),move,U,O0))
    C.sort(key=lambda z:z[:2]);n=len(C);W=C[:width]
    winner=None;s=None
    for v0,_,m,U,O0 in W:
       z=price(O0,q,cap)
       if z[0]<best[0]:winner=(m,U);best=z
    if not winner:print('no progress',rd,'candidates',n,'priced',len(W),flush=True);break
    m,T=winner;fp=f'2x8x5_m63_Q_F240-signed-stock-{best[0]}-{tag}.txt.gz';h=witness(T,q,fp)
    D.append(dict(step=rd,move=m,ledger=best,archive=fp,raw_sha=h));print(D[-1],time.perf_counter()-tt,flush=True)
  (p/f'F240-2x8x5-SIGNED-STOCK-GAUGE-{tag}.json').write_text(json.dumps(dict(start=f,before=old,best=best,records=D,cap=cap,width=width,seconds=time.perf_counter()-tt,scope='Finite exact gauges compiled with matched signed/doubling CSE; constructor witnesses verified algebraically. Compare stronger seed replay for final use.'),indent=2)+chr(10));print('final',old,best,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
