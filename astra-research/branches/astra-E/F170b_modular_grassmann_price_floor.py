"""Simultaneous grouped rank lower using finite-field reductions of independent rational subspaces."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from math import lcm
import numpy as np
from flint import fmpq_mat,nmod_mat
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
import json,time,sys
p=Path(__file__).parent
def count(d,r,P):
 a=b=1
 for j in range(r):a*=P**d-P**j;b*=P**r-P**j
 assert a%b==0;return a//b
def spaces_p(d,r,P):
 for I in combinations(range(d),r):
    J=[j for j in range(d) if j not in I];Z=[(i,j)for i,x in enumerate(I)for j in J if j>x]
    X=np.zeros((r,d),dtype=np.int64)
    for i,x in enumerate(I):X[i,x]=1
    for v in product(range(P),repeat=len(Z)):
       for (i,j),w in zip(Z,v,strict=True):X[i,j]=w
       yield X
def mod(M,P,den=None):
 if den is None:
    return np.array([[int(t.numerator)*pow(int(t.denominator),-1,P)%P for t in s]for s in M.tolist()],dtype=np.int64)
 return np.array([[int(t*den)%P for t in s]for s in M.tolist()],dtype=np.int64)

def run(r):
 F=json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['actual_shape']==[12,84,78] and z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F170a-R45-MODULAR-PENCIL-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 @lru_cache(None)
 def planes(P0,side,i):
    M=X[i]if not side else Y[i];n=M.ncols();cases=count(n,r,P0)
    if cases>5000:return None
    L0=[]
    for G in NG:
      U=[A[k][1]*M if not side else (M.transpose()*A[k][2]).transpose() for k in G]
      w=lcm(*(int(x.denominator)for V in U for x in V.entries()),*(int((V*S[k]).denominator)for V,k in zip([V for V in U],G,strict=True)for V in V.entries()))
      W=[mod(V*S[k]if not side else V,P0,w)for k,V in zip(G,U,strict=True)];L0.append(np.stack(W))
    V={}
    for E0 in spaces_p(n,r,P0):
       z=[]
       for G in L0:
          m=len(G);K=(G@E0.T)%P0;Z0,d0=nmod_mat(K.reshape(m,-1).T.tolist(),P0).rref();rows0=[[int(Z0[i,j])for j in range(m)] for i in range(d0)]
          z.append(tuple(tuple(w)for w in rows0))
       z=tuple(z)
       if z not in V:V[z]=E0.tolist()
    return cases,V
 @lru_cache(None)
 def rr(p0,a,b,m):
    if not a or not b:return 0
    M=nmod_mat([list(t)for t in a],p0)*nmod_mat([list(t)for t in b],p0).transpose();return M.rank()
 for i,j in Prior:
   x,y=X[i],Y[j];z=Prior[i,j];mask=LB[i]|RB[j];low=z['low'];floor=z['prices'][:];cert=[]
   for P0 in (2,3,5,7):
      if all(v>=W['rank'] for v,W in zip(floor,H,strict=True)):break
      a,b=planes(P0,0,i),planes(P0,1,j)
      if a is None or b is None:continue
      bb=[];best=[10**50]*len(H);at=[None]*len(H)
      if len(a[1])*len(b[1])>120000:continue
      for l,c in a[1].items():
       for m,d0 in b[1].items():
         Q=[];v0=0
         for g,G in enumerate(G0):
            if len(G)==1:Q.append(low[g]);continue
            u=max(low[g],rr(P0,l[v0],m[v0],len(G)));v0+=1;Q.append(u)
         for k,Pr in enumerate(cuts):
            v=sum(B[q]for B,q in zip(Pr,Q,strict=True))
            if v<best[k]:best[k]=v;at[k]=[c,d0,Q]
      floor=[max(a,b)for a,b in zip(floor,best,strict=True)]
      cert.append(dict(prime=P0,total_spaces=[a[0],b[0]],distinct_projected_group_masks=[len(a[1]),len(b[1])],lower=best,modular_attainers=at))
   J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert))
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous lower on grouped catalogue-price with fixed grouping and given uniform A/B/high/low widths; all GL_d(Q), no cross-group transfer. In each saturated singleton case all rational projected subspaces descend to full-dimensional subspaces modulo each prime using primitive coefficient lattices in their own ambient bases. Pairing is deliberately not required mod p; raw rational group rank is >= mod p after clearing one common denominator per side/channel, and independent basis changes do not affect rank. Simultaneous sum of prices minimized over all pairs of finite-field Grassmannians (deduplicated by packed group row-space tuple), maximum over tested primes. No tensor/global rank lower.')
 (p/f'F170b-R45-MODULAR-GRASSMANN-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
