"""Find projected Koszul gap 0/1, including non-middle exterior powers."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json,random,numpy as np
from flint import nmod_mat
p=65521;rng=random.Random(499)
H=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(H[H.index('F,U=seed()'):H.index('O={}\nfor')].replace('F,U=seed()',"F,U=__import__('fmm_ballard_standard_cyclic_two_fixed').seed()"));
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--tries',type=int,default=5);P.add_argument('--rng',type=int,default=499);P.add_argument('--sparse-first',type=int,default=2);a=P.parse_args();rng.seed(a.rng);J=json.loads(Path(a.source).read_text())['survivors'];skip={tuple(t) for t in json.loads(Path(a.skip).read_text())};
def mkF(T,pp):
 d,b,c=T.shape;I=list(combinations(range(d),pp));Q={J:i for i,J in enumerate(combinations(range(d),pp+1))};M=np.zeros((len(Q)*c,len(I)*b),dtype=np.int64)
 for i,J in enumerate(I):
    for k in range(d):
     if k in J:continue
     j=Q[tuple(sorted((*J,k)))];M[j*c:(j+1)*c,i*b:(i+1)*b]=(-1)**sum(z<k for z in J)*T[k].T
 return M
O={};n0=0
for ix,z in enumerate(J):
 ids=z['ids'];r=z['goal'];
 if tuple(ids) in skip:continue
 W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];L=[];done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];D,b,c=map(len,(X,Y,Z));
  for d in range(3,D):
   cand=[(pp,comb(d-1,pp)*r) for pp in range(1,d-1) if min(b*comb(d,pp),c*comb(d,pp+1))>=comb(d-1,pp)*r-1]
   if not cand:continue
   for it in range(a.tries):
    if it<a.sparse_first:P0=np.eye(D,dtype=np.int64)[rng.sample(range(D),d),:]
    elif it%3==0:P0=np.asarray([[rng.choice([-1,0,0,0,1]) for _ in range(D)] for _ in range(d)],dtype=np.int64)
    else:P0=np.asarray([[rng.randint(-1,1) for _ in range(D)] for _ in range(d)],dtype=np.int64)
    Z0=P0@X;T=np.einsum('ir,jr,kr->ijk',Z0,Y,Z)
    for pp,k0 in cand:
     F=mkF(T,pp);r0=nmod_mat((F%p).tolist(),p).rank()
     if r0>=k0-1:L.append(dict(ids=ids,mode=m,dims=[d,b,c],p=pp,rank=r0,target=k0,cap=min(b*comb(d,pp),c*comb(d,pp+1)),coords=R,projector=P0.tolist()))
     if r0>k0:done=True;break
    if done:break
   if done:break
  if done:break
 if L:
  O[ix]=sorted(L,key=lambda z:(z['target']-z['rank'],z['dims'][0]));Path(a.out).write_text(json.dumps(O,indent=2));print(ix,len(L),O[ix][0]['rank'],O[ix][0]['target'],O[ix][0]['dims'],flush=True)
 n0+=1
 if n0%20==0:print('done',n0,'hit',len(O),flush=True)
