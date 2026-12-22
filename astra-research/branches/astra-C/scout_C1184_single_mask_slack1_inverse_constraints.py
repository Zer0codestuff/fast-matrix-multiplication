#!/usr/bin/env python3
"""One-sided trace mask M22t, length 3t-1: native quotient-image slack-one bilinear rank condition."""
from itertools import product,combinations
from pathlib import Path
import json, random
import numpy as np
from scout_C1181_octonion_saturated_pairspace_atlas import null_basis
from scout_C1175_octonion_mixed_packet_atlas import rank,P
from verify_C1160_octonion_local_compression import inv

def chart(x):
 p=next(i for i,s in enumerate(x) if s%P);i0=pow(int(x[p]),-1,P);
 M=[]
 for i in range(4):
    if i==p:continue
    v=[int(j==i) for j in range(4)];v[p]=-int(x[i])*i0%P;M.append(v)
 return np.array(M,dtype=np.int64)

def wedge(a):
 x,y,z=a;return np.array([[-y,x,0],[-z,0,x],[0,-z,y]])

def forms(a,x,p=P):
 pi=chart(x);u,v,w=pi.reshape(3,2,2);Z=np.zeros((2,2),dtype=np.int64);
 K=np.block([[-v,u,Z],[-w,Z,u],[Z,-w,v]])%p;Kinv=np.array(inv(K.tolist())).reshape(3,2,3,2).transpose(0,2,1,3).reshape(3,3,4)
 G=[Kinv[:,:,j]@wedge(pi@a) %p for j in range(4)];
 Q=[]
 for i,j in combinations(range(3),2):
    for k,l in combinations(range(3),2):
        M= np.array([A[i,k] for A in G])[:,None] * np.array([A[j,l] for A in G])[None,:] - np.array([A[i,l] for A in G])[:,None] * np.array([A[j,k] for A in G])[None,:]
        Q.append([int(M[r,s]+(M[s,r] if r!=s else 0))%p for r in range(4) for s in range(r,4)])
 return Q

if __name__=='__main__':
 out=[];rng=random.Random(1184);
 for a in ((1,0,0,0),(1,0,0,1)):
    Q=[]; W=[]
    for _ in range(60):
        x=tuple(rng.randint(-3,3) for _ in range(4));
        if (x[0]*x[3]-x[1]*x[2])%P==0:continue
        Q+=forms(np.array(a,dtype=np.int64),x); W.append(x)
    Q=np.array(Q,dtype=np.int64);N,r=null_basis(Q);out.append(dict(short_head=a,chart_centers=W,quad_rank=r,null_basis=N.tolist()));print(out[-1]['short_head'],r,N.tolist())
 Path('C-FMM-1184-SLACK1-SINGLE-MASK-OVERLAPS.json').write_text(json.dumps(out,indent=2)+'\n')
