"""Full and projected Koszul envelope search on exactly pinned first quotients."""
from pathlib import Path
from itertools import combinations
from math import comb,lcm
import argparse,json,random,numpy as np
from flint import nmod_mat
from sympy import Matrix,Rational
p=65521;rng=random.Random(526)
H=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(H[H.index('F,U=seed()'):H.index('O={}\nfor')].replace('F,U=seed()',"F,U=__import__('fmm_ballard_standard_cyclic_two_fixed').seed()"));H=Path('fmm_Ballard_ten_projected_koszul_profile.py').read_text();exec(H[H.index('def mkF('):H.index('O={};n0=')]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--only',default='139,164');P.add_argument('--tries',type=int,default=10);a=P.parse_args();J=json.loads(Path(a.source).read_text());O={}
for ix,rr in J.items():
 if ix not in a.only.split(','):continue
 q=next(z for z in reversed(rr) if 'forced_value'in z);ids=q['ids'];m0=q['mode'];P1=[];goal=9-len(q['chart']);
 for G in q['basis']:
  B=Matrix(G);I=list(B.T.rref()[1]);P1.append(B[I,:].inv()*Matrix.eye(9)[I,:])
 K,V=q['chart'],q['kept'];Z=Matrix([Rational(v) for v in q['forced_value']]).reshape(len(V),len(K));P1[0]=P1[0][V,:]-Z*P1[0][K,:];P1=[np.asarray((G*lcm(*(v.q for v in G))).tolist(),dtype=np.int64) for G in P1];
 W=[P1[j]@term[ids,(j+m0)%3,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];P1=[G[k,:] for G,k in zip(P1,R)];L=[];done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];D,b,c=map(len,(X,Y,Z));
  for d in range(3,D+1):
   cand=[(pp,comb(d-1,pp)*goal) for pp in range(1,d-1) if min(b*comb(d,pp),c*comb(d,pp+1))>=comb(d-1,pp)*goal-1]
   if not cand:continue
   for it in range(a.tries if d<D else 1):
    P0=np.eye(D,dtype=np.int64)[rng.sample(range(D),d),:] if it<2 or d==D else np.asarray([[rng.randint(-1,1) for _ in range(D)] for _ in range(d)],dtype=np.int64);Z0=P0@X;T=np.einsum('ir,jr,kr->ijk',Z0,Y,Z)
    for pp,k0 in cand:
     F=mkF(T,pp);r0=nmod_mat((F%p).tolist(),p).rank()
     if r0>=k0-1:L.append(dict(ids=ids,mode=(m0+m)%3,dims=[d,b,c],p=pp,rank=r0,target=k0,cap=min(b*comb(d,pp),c*comb(d,pp+1)),coords=[list(range(9))]*3,projectors=[(P0@P1[m]).tolist(),P1[(m+1)%3].tolist(),P1[(m+2)%3].tolist()],goal=goal))
     if r0>k0:done=True;break
    if done:break
   if done:break
  if done:break
 O[ix]=L;print(ix,goal,len(L),flush=True);Path(a.out).write_text(json.dumps(O,indent=2))
