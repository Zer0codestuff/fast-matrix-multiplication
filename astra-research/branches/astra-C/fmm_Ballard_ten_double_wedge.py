"""Double Koszul scout (p=q=1), with exact modular rank certificates."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,random,numpy as np
from flint import nmod_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
p=65521;rng=random.Random(515)
H=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(H[H.index('F,U=seed()'):H.index('O={}\nfor')]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--tries',type=int,default=5);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];skip={tuple(t) for t in json.loads(Path(a.skip).read_text())}
def dw(T):
 a,b,c=T.shape;U={v:i for i,v in enumerate(combinations(range(a),2))};V={v:i for i,v in enumerate(combinations(range(b),2))};F=np.zeros((len(U)*len(V),a*b*c),dtype=np.int64)
 for i,j in product(range(a),range(b)):
    for k,l in product(range(a),range(b)):
      if i==k or j==l:continue
      u=U[tuple(sorted((i,k)))];v=V[tuple(sorted((j,l)))];sg=(1 if k<i else -1)*(1 if l<j else -1)
      F[u*len(V)+v,(i*b+j)*c:(i*b+j+1)*c]=sg*T[k,l,:]
 return F
O={}
for ix,z in enumerate(J):
 ids=z['ids'];r=z['goal']
 if tuple(ids) in skip:continue
 W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];L=[];done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];D1,D2,C=map(len,(X,Y,Z));
  for a1,b1 in product(range(4,D1+1),range(4,D2+1)):
   t=(a1-1)*(b1-1)*r;cap=min(a1*b1*C,a1*(a1-1)*b1*(b1-1)//4)
   if cap<t:continue
   for it in range(a.tries if (a1,b1)!=(D1,D2) else 1):
    P0=np.eye(D1,dtype=np.int64)[rng.sample(range(D1),a1),:] if it<2 or a1==D1 else np.asarray([[rng.randint(-1,1) for _ in range(D1)] for _ in range(a1)])
    P1=np.eye(D2,dtype=np.int64)[rng.sample(range(D2),b1),:] if it<2 or b1==D2 else np.asarray([[rng.randint(-1,1) for _ in range(D2)] for _ in range(b1)])
    T=np.einsum('ir,jr,kr->ijk',P0@X,P1@Y,Z);F0=dw(T);r0=nmod_mat((F0%p).tolist(),p).rank()
    if r0>=t-1:L.append(dict(ids=ids,mode=m,dims=[a1,b1,C],rank=r0,target=t,cap=cap,coords=R,projectors=[P0.tolist(),P1.tolist()]))
    if r0>t:done=True;break
   if done:break
  if done:break
 if L:
  O[ix]=sorted(L,key=lambda z:(z['target']-z['rank'],z['dims'][0]));Path(a.out).write_text(json.dumps(O,indent=2));print(ix,len(L),O[ix][0]['rank'],O[ix][0]['target'],O[ix][0]['dims'],flush=True)
Path(a.out).write_text(json.dumps(O,indent=2))
