"""Additional full, unprojected Koszul rank profiles for decuple residuals."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse, json, numpy as np
from fmm_ballard_standard_cyclic_two_fixed import seed
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',default='');a=P.parse_args();p=65521
F,U=seed();t=[np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]];term=np.concatenate(t)
try:excluded={tuple(q) for q in json.loads(Path(a.skip).read_text())}
except (ValueError,FileNotFoundError):excluded=set()
J=json.loads(Path(a.source).read_text())['survivors']
helper=Path('fmm_Ballard_ten_commutator_koszul.py').read_text();exec('def piv('+helper.split('def piv(')[1].split('def inverse')[0])
D={}
for ix,g in enumerate(J):
 ids=g['ids']
 if tuple(ids) in excluded:continue
 W=[term[ids,j,:].T for j in range(3)];R=[piv(X.T)[1] for X in W];W=[X[I,:] for X,I in zip(W,R)];L=[]
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];d,b,c=map(len,(X,Y,Z));
  T=np.einsum('ir,jr,kr->ijk',X,Y,Z).transpose(0,2,1)
  for pp in range(1,d-1):
   t=comb(d-1,pp)*g['goal'];cap=min(comb(d,pp)*b,comb(d,pp+1)*c)
   if cap<t-8:continue
   I=list(combinations(range(d),pp));Q={J:i for i,J in enumerate(combinations(range(d),pp+1))};M=np.zeros((len(Q)*c,len(I)*b),dtype=np.int64)
   for i,J in enumerate(I):
    for k in range(d):
     if k in J:continue
     j=Q[tuple(sorted((*J,k)))];M[j*c:(j+1)*c,i*b:(i+1)*b]=(-1)**sum(z<k for z in J)*T[k]
   rr,cc=piv(M,t+1);L.append(dict(ids=ids,mode=m,dims=[d,b,c],p=pp,rank=len(rr),target=t,cap=cap,coords=R))
 if L:D[ix]=sorted(L,key=lambda z:z['target']-z['rank'])
Path(a.out).write_text(json.dumps(D,indent=2));
for i,r in sorted(D.items(),key=lambda z:z[1][0]['target']-z[1][0]['rank'])[:30]:print(i,r[0],flush=True)
