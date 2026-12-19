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
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X0=F[0]['source'];q=tuple(X0['shape']);file=X0['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=X0['group_tags'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 NLOW=(0,8,14,20,26,31,37,43) # Yang and Jeserigk exact rank-four-two-four bound, pinned 53e9608398bbeaaa7b9306d5b732f23ff6997171
 J=[];cuts=[];desired=45069;H=[]
 for q0 in range(12):
   if (82-7*q0)%r or 82<=7*q0:continue
   h=(82-7*q0)//r
   def price(w):return P[tuple(sorted((6,24,w)))]if 0<w<=96 else int(w>96)*10**12
   cuts.append([[price(k*q0+m*h) for m in range(k+1)]for k in map(len,G0)])
   H.append(dict(base=q0,high=h))
 @lru_cache(None)
 def opt(s1,s3):
    R=[]
    for C0 in cuts:
      p0=sum(C0[i][v]for i,v in enumerate(s1)if v>=0);t0=sum(v for v in s1 if v>=0);dp={t0:p0};j=0
      for i,m in enumerate(s1):
        if m>=0:continue
        cp={}
        for g,v in dp.items():
           for u in range(s3[j],len(C0[i])):cp[g+u]=min(cp.get(g+u,10**18),v+C0[i][u])
        dp=cp;j+=1
      R.append(min((v for a,v in dp.items()if a>=NLOW[r]),default=10**18))
    return R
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
 for i,x in enumerate(X):
  for j,y in enumerate(Y):
   if (y.transpose()*x).rank()<r:continue
   mask=LB[i]|RB[j];low=tuple(1-((mask>>idx.index(g))&1) if g in idx else -1 for g in range(len(G0)));floor=opt(low,tuple(0 for _ in NG));prev=floor[:];cert=[]
   for P0 in (2,3,5,7):
      if all(v>=desired for v in floor):break
      a,b=planes(P0,0,i),planes(P0,1,j)
      if a is None or b is None:continue
      best=[10**50]*len(H);at=[None]*len(H)
      if len(a[1])*len(b[1])>120000:continue
      for l,c in a[1].items():
       for m,d0 in b[1].items():
         Q=[];v0=0
         for g,G in enumerate(G0):
            if len(G)==1:continue
            u=rr(P0,l[v0],m[v0],len(G));v0+=1;Q.append(u)
         V=opt(low,tuple(Q))
         for k,v in enumerate(V):
            if v<best[k]:best[k]=v;at[k]=[c,d0,Q]
      floor=[max(a,b)for a,b in zip(floor,best,strict=True)]
      cert.append(dict(prime=P0,total_spaces=[a[0],b[0]],distinct_projected_group_masks=[len(a[1]),len(b[1])],lower=best,modular_attainers=at))
   J.append(dict(left=i,right=j,ambient_dims=[x.ncols(),y.ncols()],prices=floor,prior=prev,cert=cert))
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(**z,shape=[12,96,82],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=45069)for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous two-level grouped catalogue price lower at fixed uniform A/B for exact total widths. Same methods as F125, but prices dynamically fill any integer true ranks componentwise above modular ranks satisfying independent actual contraction rank lower Yang and below original group sizes. Pairing not assumed modulo p. Cap96 leaf menu. Not a tensor/global rank lower.')
 (p/f'F153a-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
