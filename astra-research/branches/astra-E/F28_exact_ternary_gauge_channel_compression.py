"""One-wide p7: exact rank, not just support count, of each signed common-A channel contraction."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,combinations
from time import perf_counter
import numpy as np
from sympy import Matrix
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
import sys,json
p=Path(__file__).parent
def run(bound):
  tm=perf_counter();Q=(2,4,7);f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json'
  S=next(v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')==f);T=outer_read(Q,S)
  H=defaultdict(list);weights=[]
  for t,X in enumerate(T):
     a=[F(str(v))for v in list(X[0])];z=next(x for x in a if x);weights.append(z)
     H[tuple(x/z for x in a)].append(t)
  O=list(H.values());assert len(O)==23 and all(len(K)==2 for K in O)
  W=[]
  vals=tuple(range(-bound,bound+1))
  from math import gcd
  V=np.array([v for v in product(vals,repeat=7)if next((x for x in v if x),0)>0 and gcd(*v)==1],dtype=np.int32)
  L=V.copy()
  assert all(t.denominator==1 for t in weights)
  A=np.array([[[int(x)for x in r]for r in z[1].tolist()]for z in T],dtype=np.int32)
  B=np.array([[[int(x)for x in r]for r in z[2].tolist()]for z in T],dtype=np.int32)
  w=np.array([int(t)for t in weights],dtype=np.int32)
  bv=np.einsum('tij,kj->tki',A,V)
  lc=np.einsum('ki,tij->tkj',L,B)
  prices=[(2228,2385,2594),(6476,6809,7385)]
  best={(i,j):10**9 for i in range(len(prices))for j in range(2)};cur={};hist=Counter()
  # Each chunk controls transient memory when expanding tests past ternary.
  for u in range(0,len(V),64):
     v=V[u:u+64];nl=len(v);size=(nl,len(L));mask=(v@L.T)!=0
     CC=[np.zeros(size,dtype=np.int8)for _ in range(6)]
     for i,j in O:
        U0,U1=bv[i,u:u+nl,:],bv[j,u:u+nl,:];W0,W1=lc[i],lc[j]
        Q0=np.einsum('ki,lj->klij',U0,W0)*w[i]+np.einsum('ki,lj->klij',U1,W1)*w[j]
        # All entries and the resulting 2×2 minors are exact signed integers.
        s=np.any(Q0,axis=(2,3));r=np.zeros(size,dtype=bool)
        for k,l in combinations(range(4),2):
           r|=Q0[:,:,k,0].astype(np.int64)*Q0[:,:,l,1]-Q0[:,:,l,0].astype(np.int64)*Q0[:,:,k,1]!=0
        CC[0]+=~s;CC[1]+=s&~r;CC[2]+=r
        c0=np.any(U0,axis=1)[:,None]&np.any(W0,axis=1)[None,:]
        c1=np.any(U1,axis=1)[:,None]&np.any(W1,axis=1)[None,:]
        CC[3]+=~(c0|c1);CC[4]+=c0^c1;CC[5]+=c0&c1
     assert np.all(CC[0]+CC[1]+CC[2]==23)
     assert np.all(CC[3]+CC[4]+CC[5]==23)
     hist['rank compression matrices']+=int(((CC[1]+2*CC[2])<(CC[4]+2*CC[5]))[mask].sum())
     hist['total pairs']+=int(mask.sum())
     for i,(r0,r1,r2) in enumerate(prices):
        for j in range(2):
           W0=CC[3*j+0].astype(np.int32)*r0+CC[3*j+1].astype(np.int32)*r1+CC[3*j+2].astype(np.int32)*r2
           W0[~mask]=10**8;q=int(W0.argmin());a,b=divmod(q,len(L));cost=int(W0[a,b])
           if cost<best[i,j]:
              best[i,j]=cost
              cur[i,j]=dict(v=v[a].tolist(),left=L[b].tolist(),cost=cost,groups=[int(C[a,b])for C in CC],bounds=prices[i],method=j)
     if u%1024==0:print(u,len(V),best,'s',perf_counter()-tm,flush=True)
  W=list(cur.values())
  for K in W:
     v,la=Matrix(K['v']),Matrix([K['left']]);assert (la*v).det()
     H=Matrix.hstack(v,*la.nullspace());assert H.det()
     V0=[]
     for x,y,z in T:V0.append((x,y*H,H.inv()*z))
     assert all((H.inv()[0,:]*z)[0,k]==(la*z)[0,k]/(la*v)[0,0] for _,__,z in T for k in range(Q[0]))
     K['gauge']=[[str(r)for r in a]for a in H.tolist()]
  J=dict(bound=bound,candidates=len(V),timing=perf_counter()-tm,stats=hist,winners=W,source=f)
  (p/f'F28-TERNARY-GAUGE-CHANNEL-bound{bound}.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
