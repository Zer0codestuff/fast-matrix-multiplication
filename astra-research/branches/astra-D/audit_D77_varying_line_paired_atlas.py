"""Purely finite rank-valued analogue of D63, exact paired ambient pencil geometry at p7/r5."""
from pathlib import Path
from itertools import product
from collections import Counter
from math import lcm
from fractions import Fraction as F
import time,json,sys
sys.path.insert(0,str(Path(__file__).parent.parent/'astra-E'))
import numpy as np
from F33_p7_pencil_atlas import source,spaces,pair,C
from F35_p7_pencil_uneven_ab import check
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(extend):
 t0=time.time();r=5
 dim,f,N,Q,W,T=source();old=json.loads((D/'audit_D77_r5_varying_line_enriched_checkpoint.json').read_text());L,L0,X,B,BR=spaces(old,'left',N,Q,W,7-r,extend);R,R0,Y,C0,CR=spaces(old,'right',N,Q,W,7-r,extend)
 def int_rows(S):
    n=np.zeros((len(S),2,7),dtype=np.int64)
    for i,Z in enumerate(S):
      for j,z in enumerate(Z):
         d=lcm(*(int(x.denominator)for x in z))
         n[i,j]=[int(x*d)for x in z]
    return n,np.array([len(Z)for Z in S],dtype=np.int8)
 ls,lm=int_rows(L);rs,rm=int_rows(R);bound=7*int(np.max(np.abs(ls)))*int(np.max(np.abs(rs)));assert 2*bound*bound<2**62
 lo=np.array([i for i,j in Q]);hi=np.array([j for i,j in Q]);XL=X[:,lo];XH=X[:,hi];YL=Y[:,lo];YH=Y[:,hi];powers=1<<np.arange(23,dtype=np.int64)
 all={};check0=0;good=0
 for u in range(0,len(L),24):
    e=min(len(L),u+24)
    A0=XL[u:e,None,:]&YL[None,:,:];B0=XH[u:e,None,:]&YH[None,:,:];V0=A0+B0-((A0&B0)&(B[u:e,None,:]|C0[None,:,:]));assert V0.max()<=2
    for i,j,k in zip(*np.nonzero(A0&B0&B[u:e,None,:]&C0[None,:,:])):
      a,b=Q[k]
      if W[a]+W[b]*BR[u+i][k]*CR[j][k]==0:V0[i,j,k]=0
    v0=np.einsum('iak,jbk->ijab',ls[u:e],rs)
    required=lm[u:e,None]+rm[None,:]-2
    P0=(required<=0)|((required==1)&(v0!=0).any(axis=(2,3)))|((required==2)&(v0[:,:,0,0]*v0[:,:,1,1]!=v0[:,:,0,1]*v0[:,:,1,0]))
    assert np.all(V0.sum(2)[P0]>=31)
    code1=(V0>0)@powers;code2=(V0==2)@powers;arr=code1 | (code2<<23)
    i,j=np.nonzero(P0);check0+=P0.size;good+=len(i)
    val,pos=np.unique(arr[i,j],return_index=True)
    for z,b in zip(val,pos):
      if int(z) not in all:all[int(z)]=(u+int(i[b]),int(j[b]))
 print('valued profiles',len(all),'ambient pairs',check0,'feasible',good,'s',time.time()-t0,flush=True)
 # Monotone price dominance: feasible worst-case row budgets form a subset order on 46 bits.
 def front(A):
   K=sorted(A,key=lambda v:(v.bit_count(),v));Z=np.zeros(len(K),dtype=np.int64);n=0
   for v in K:
      if not np.any((Z[:n]&v)==Z[:n]):Z[n]=v;n+=1
   return Z[:n].tolist()
 B0=front(all);print('nondominated ambient',len(B0),'s',time.time()-t0,flush=True)
 obj={};audit_pr=np.tile(np.arange(3,dtype=np.int64),(23,1))
 for z in B0:
   i,j=all[z];H=pair(L0[i],R0[j],r);assert H is not None
   c,profile,raw=check(H,N,Q,W,r,audit_pr);k=sum((1<<h)*int(x>0)+(1<<(23+h))*int(x==2)for h,x in enumerate(profile));assert k&z==k
   if k not in obj:obj[k]=dict(profile=profile,uncompressed_profile=raw,left_index=i,right_index=j,paired_minor_r=r,det=str(H.det()),G=[[str(x)for x in R]for R in H.tolist()])
 Ki=front(obj);J=dict(source=f,threshold=r,extension=extend,scope='rank profiles certified by full ambient restrictions, among all paired candidates from the finite generated space family; actual compatible split may do additional reductions, NOT all rational pencils/gauges',groups=Q,ambient_pairs=check0,paired=good,integer_product_bound=bound,distinct_vectors=len(all),ambient_maximal=len(B0),actual_maximal=len(Ki),profiles=[obj[k]for k in Ki],seconds=time.time()-t0)
 (p/f'D77-VARYING-LINE-CHANNEL-ATLAS-r5-step{extend}.json').write_text(json.dumps(J,separators=(',',':'))+'\n');print({k:v for k,v in J.items()if k not in ('profiles','groups')},Counter(sum(z['profile'])for z in J['profiles']),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
