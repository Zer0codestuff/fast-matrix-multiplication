"""Gauge-fixed tangent rank and stabilizer orbit dimension for 3×3×6/40."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat
from E80_smirnov_336_exact_flip import native
from time import perf_counter
import json
p=Path(__file__).resolve().parent
P=10000019
def mf(x):return x.numerator*pow(x.denominator,-1,P)%P
def run():
  for i0 in (14,22):
    t0=perf_counter();Q,T,src=native(i0);S=[Q[k]*Q[(k+1)%3]for k in range(3)]
    L=[];R=[];Z=[]
    pinned=[[next(i for i,v in enumerate(t[k+1])if v)for k in (0,1)]for t in T]
    for j,(w,*U)in enumerate(T):
      for k in range(3):
        a,b=(k+1)%3,(k+2)%3
        for i in range(S[k]):
            if k<2 and pinned[j][k]==i:continue
            X=np.zeros(S[0]*S[1]*S[2],dtype=np.int64)
            for x,y in product(range(S[a]),range(S[b])):
                if not U[a][x]or not U[b][y]:continue
                N=[0]*3;N[k]=i;N[a]=x;N[b]=y;X[(N[0]*S[1]+N[1])*S[2]+N[2]]=mf(w*U[a][x]*U[b][y])
            L.append(X);R.append((j,k,i))
    A={}
    for k in range(3):
       m=Q[k]
       for a,b in product(range(m),repeat=2):
          h=(k+2)%3;Z0={}
          for j,(w,*T0)in enumerate(T):
             Y0=[F(0)]*S[k];Y1=[F(0)]*S[h]
             for m0 in range(Q[(k+1)%3]):Y0[a*Q[(k+1)%3]+m0]=T0[k][b*Q[(k+1)%3]+m0]
             for m0 in range(Q[h]):Y1[m0*m+b]=-T0[h][m0*m+a]
             G=[None]*3;G[k]=Y0;G[h]=Y1;G[(k+1)%3]=[0]*S[(k+1)%3]
             gauge=[]
             for i in (0,1):
                i1=pinned[j][i];u=G[i][i1]/T0[i][i1];gauge.append(u)
                if u:G[i]=[x-u*v for x,v in zip(G[i],T0[i],strict=True)]
             G[2]=[x+(gauge[0]+gauge[1])*v for x,v in zip(G[2],T0[2],strict=True)]
             Z0[j]=G
          A[k,a,b]=[mf(F(Z0[j][k][i]))for j,k,i in R]
    H=nmod_mat(A.values().__iter__().__next__() and list(A.values()),P);s=H.rank()
    M=nmod_mat(np.stack(L,axis=1).tolist(),P);r=M.rank()
    assert not any((M*H.transpose()).entries()),'gauge signs'
    O=dict(source_id=i0,source=src,shape=Q,columns=len(R),jacobian_rank=r,nullity=len(R)-r,orbit_dim=s,beyond_orbit=len(R)-r-s,seconds=perf_counter()-t0)
    print(O,flush=True)
    (p/f'E81-3x3x6-tangent-source{i0}.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
