#!/usr/bin/env python3
"""Independent generic kernel reconnaissance for the actual 6³ 22 and 26 residual targets."""
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction
from collections import Counter
import json
import sympy as S
from fmm_a2203_kernel_dissection_no_double_replay import f

def null(A,q):
 M=[list(map(lambda x:x%q,r))for r in A];n=len(M[0]);k=0;C=[]
 for j in range(n):
    v=next((i for i in range(k,len(M))if M[i][j]),None)
    if v is None:continue
    M[k],M[v]=M[v],M[k];t=pow(M[k][j],-1,q);M[k]=[(x*t)%q for x in M[k]]
    for i in range(len(M)):
      if i==k:continue
      t=M[i][j]
      if t:M[i]=[(a-t*b)%q for a,b in zip(M[i],M[k])]
    C.append(j);k+=1
 U=[]
 for j in range(n):
    if j in C:continue
    z=[0]*n;z[j]=1
    for i,k in enumerate(C):z[k]=-M[i][j]%q
    U.append(z)
 return U
def shape(T):return [max(u[i]for u in T)+1 for i in range(3)]

def survey(T,seed):
 Q=1009;rng=Random(seed);d=shape(T);O={}
 for h in range(3):
    i,j=(h+1)%3,(h+2)%3;N=[];L=[];tr=[];rqs=[]
    for k in range(150):
      if k<d[h]:v=[int(i==k)for i in range(d[h])]
      else:v=[rng.randrange(Q)for i in range(d[h])]
      M=[[0]*d[j]for _ in range(d[i])]
      for w,z in T.items():M[w[i]][w[j]]+=z*v[w[h]]
      R0=null(M,Q);L0=null(list(zip(*M)),Q)
      assert len(R0)+d[i]==len(L0)+d[j]
      r=d[j]-len(R0);tr.append((r,R0,L0))
    r=max(t[0]for t in tr)
    R=[q for u,V,W in tr if u==r for q in V]
    P=[q for u,V,W in tr if u==r for q in W]
    FN=null(R,Q)if R else S.eye(d[j]).tolist();FL=null(P,Q)if P else S.eye(d[i]).tolist()
    a=[int(t)for t in range(d[j])if any(v[t]for v in R)];b=[int(t)for t in range(d[i])if any(v[t]for v in P)]
    O[h]=dict(shape=[d[i],d[j]],generic_witness=r,right_span=d[j]-len(FN),left_span=d[i]-len(FL),Rsupport=a,Lsupport=b,rank_distribution=dict(Counter(t[0]for t in tr)))
    print(h,O[h],flush=True)
 return O
def main():
 A=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))
 O={}
 for H in A:
    T=f([list(map(lambda v:list(map(int,v)),t))for t in H['terms']])
    print('tensor',H['k'],H['dims'],flush=True)
    O[H['k']]=survey(T,2215+H['k'])
 Path('FMM-A2215-core17-and22-kernel-survey-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
