"""Linear consistency relaxation of the remaining real C220 class."""
import sys,argparse,math,json
from pathlib import Path
import numpy as np
from scipy.linalg import expm,qr
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--trials',type=int,default=10)
P.add_argument('--optimize',action='store_true');P.add_argument('--seed',type=int,default=247)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_seven_one_G1_constructive import cyclic,linear,excep,p,q,YY,XX,ii
rng=np.random.default_rng(a.seed)
def fit(G2,I,J,extended=False,raw=False):
 M,R,E=excep(G2);V=M[:,J];W=np.linalg.solve(V[I,:],M[I,:])
 R=R.copy();LL=[]
 for i in range(4):
    b=np.pad(V[:,i],(2,0));c=np.pad(W[i],(2,0));R-=cyclic(p,b,c)
    for j in range(4):LL.append(linear(b,np.pad(W[j],(2,0))))
 for i in range(2):
    b=YY[i];c=XX[i];R-=cyclic(q,b,c)
    for j in (range(2) if extended else [i]):LL.append(linear(b,XX[j]))
 H=np.hstack(LL);Y,res,rank,s=np.linalg.lstsq(H,R,rcond=2e-10)
 if raw:return H,R,Y,rank
 return R-H@Y
if __name__=='__main__':
 O=[]
 for i in range(a.trials):
  G2=expm(rng.normal(0,.45,(2,2)))@np.diag([1.,(-1.)**i])
  M,_,_=excep(G2);_,_,J=qr(M,pivoting=True);J=J[:4];_,_,I=qr(M[:,J].T,pivoting=True);I=I[:4]
  rr=[float(np.linalg.norm(fit(G2,I,J,j))) for j in (False,True)]
  o=dict(trial=i,diag_Q=rr[0],free_Q=rr[1])
  if a.optimize:
     for extended in (False,True):
         def fn(x):
             b,c,d=x;return fit(G2@expm(np.array([[b,c],[d,-b]])),I,J,extended)
         try:
             v=least_squares(fn,np.zeros(3),bounds=(-4,4),max_nfev=100)
             o['opt_'+('free_Q' if extended else 'diag_Q')]=float(np.linalg.norm(v.fun))
         except np.linalg.LinAlgError:pass
  print(o,flush=True);O.append(o)
  Path(a.out).write_text(json.dumps(O,indent=2))
