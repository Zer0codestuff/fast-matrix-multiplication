"""Small-coordinate/Koszul projection search for width-12 interface blocks."""
from pathlib import Path
import itertools as it,json,time,random,collections as co
import numpy as np
from flint import nmod_mat as NM
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from math import comb
P=1009
def mod(q):return q.numerator*pow(q.denominator,-1,P)%P
def wedge(Z,h,R,p,rev=False):
 a,b=(h+1)%3,(h+2)%3
 if rev:a,b=b,a
 X=np.einsum('ui,ijk->ujk',R,Z.transpose(h,a,b))%P
 s,u,v=X.shape;I=list(it.combinations(range(s),p));J=list(it.combinations(range(s),p+1));K={U:i for i,U in enumerate(J)}
 W=np.zeros((len(J)*v,len(I)*u),dtype=np.int64)
 for i,S in enumerate(I):
    for j in range(s):
       if j in S:continue
       k=K[tuple(sorted((*S,j)))];sg=(-1)**sum(x<j for x in S)
       W[k*v:(k+1)*v,i*u:(i+1)*u]=sg*X[j].T
 return NM(W.shape[0],W.shape[1],(W%P).ravel().tolist(),P).rank()
def main():
 t0=time.monotonic();rr=np.random.default_rng(1785)
 S,_,_,_=frame();E=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());R=[]
 for A in E:
    T,d=compact(tensor([S[i]for i in A['full_I']]));Z=np.zeros(d,dtype=np.int64)
    for i,c in T.items():Z[i]=mod(c)
    high=[];best=0;tally=co.Counter();winner=None
    for h in range(3):
       a,b=(h+1)%3,(h+2)%3;n=d[h]
       for s in range(2,n+1):
          for p in range(1,s-1):
             z=comb(s-1,p)
             for rev in (False,True):
                u,v=(d[b],d[a]) if rev else (d[a],d[b])
                if min(u*comb(s,p),v*comb(s,p+1))<=11*z:continue
                arr=[np.eye(n,dtype=np.int64)[list(W)]for W in it.combinations(range(n),s)]
                arr+=list(rr.integers(-2,3,(12,s,n)))
                run=0
                for X in arr:
                   if time.monotonic()-t0>56:break
                   w=wedge(Z,h,X,p,rev);run=max(run,w)
                   if w>11*z:
                      winner=dict(axis=h,reverse=rev,projection=X.tolist(),wedge=p,rank=w,capacity=z)
                      break
                print(A['I'],'axis',h,'s',s,'p',p,'rev',rev,run,'vs',11*z,flush=True)
                high.append([h,s,p,int(rev),run,z])
                if winner:break
             if winner:break
          if winner:break
       if winner:break
    R.append(dict(I=A['I'],full_I=A['full_I'],winner=winner,results=high))
    if time.monotonic()-t0>56:break
 with Path('FMM-A1785-projected-bipartite-young-flats-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
