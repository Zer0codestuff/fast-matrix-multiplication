"""Near-saturated Koszul scout after projecting the wedge mode and a second mode."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json,random,numpy as np
from flint import nmod_mat
p=65521;rng=random.Random(511)
H=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(H[H.index('F,U=seed()'):H.index('O={}\nfor')].replace('F,U=seed()',"F,U=__import__('fmm_ballard_standard_cyclic_two_fixed').seed()"));H=Path('fmm_Ballard_ten_projected_koszul_profile.py').read_text();exec(H[H.index('def mkF('):H.index('O={};n0=')]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--tries',type=int,default=5);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];skip={tuple(t) for t in json.loads(Path(a.skip).read_text())};
def rnd(d,D,i):
 if d==D:return np.eye(D,dtype=np.int64)
 if i<2:return np.eye(D,dtype=np.int64)[rng.sample(range(D),d),:]
 if i%2==0:return np.asarray([[rng.choice([-1,0,0,0,1]) for _ in range(D)] for _ in range(d)],dtype=np.int64)
 return np.asarray([[rng.randint(-1,1) for _ in range(D)] for _ in range(d)],dtype=np.int64)
O={};n0=0
for ix,z in enumerate(J):
 ids=z['ids'];r=z['goal']
 if tuple(ids) in skip:continue
 W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];L=[];done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];D,b0,c0=map(len,(X,Y,Z));
  for b,c in [(b0-1,c0),(b0,c0-1),(b0-2,c0),(b0,c0-2),(b0-1,c0-1)]:
   if min(b,c)<6:continue
   for d in range(3,D+1):
    cand=[(pp,comb(d-1,pp)*r) for pp in range(1,d-1) if min(b*comb(d,pp),c*comb(d,pp+1))>=comb(d-1,pp)*r-1]
    if not cand:continue
    for it in range(a.tries):
     P0,P1,P2=rnd(d,D,it),rnd(b,b0,it),rnd(c,c0,it); T=np.einsum('ir,jr,kr->ijk',P0@X,P1@Y,P2@Z)
     for pp,k0 in cand:
      F=mkF(T,pp);r0=nmod_mat((F%p).tolist(),p).rank()
      if r0>=k0-1:L.append(dict(ids=ids,mode=m,dims=[d,b,c],p=pp,rank=r0,target=k0,cap=min(b*comb(d,pp),c*comb(d,pp+1)),coords=R,projectors=[P0.tolist(),P1.tolist(),P2.tolist()]))
      if r0>k0:done=True;break
     if done:break
    if done:break
   if done:break
  if done:break
 if L:
  O[ix]=sorted(L,key=lambda z:(z['target']-z['rank'],z['dims'][0]));Path(a.out).write_text(json.dumps(O,indent=2));print(ix,len(L),O[ix][0]['rank'],O[ix][0]['target'],O[ix][0]['dims'],flush=True)
 n0+=1
 if n0%10==0:print('done',n0,'hit',len(O),flush=True)
