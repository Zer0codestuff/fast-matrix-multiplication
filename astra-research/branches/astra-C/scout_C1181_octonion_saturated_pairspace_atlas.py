#!/usr/bin/env python3
"""Exact mod p: saturated degree-2 Koszul images force simultaneous first/long factor loci."""
from itertools import permutations,combinations,product
import json,math
from pathlib import Path
import numpy as np
from scout_C1175_octonion_mixed_packet_atlas import atoms,rank,mrec,P


def null_basis(M):
 M=M%P;d=0;ps=[]
 for j in range(M.shape[1]):
    z=np.flatnonzero(M[d:,j]);
    if not z.size:continue
    i=d+int(z[0]);
    if i!=d:M[[i,d]]=M[[d,i]]
    a=pow(int(M[d,j]),-1,P);M[d,j:]=a*M[d,j:]%P
    f=M[:,j,None].copy();f[d]=0;M[:,j:]=(M[:,j:]-f*M[d,j:])%P
    d+=1;ps.append(j)
    if d==M.shape[0]:break
 fs=sorted(set(range(M.shape[1]))-set(ps));B=np.zeros((len(fs),M.shape[1]),dtype=np.int64)
 if fs:
    B[np.arange(len(fs)),fs]=1;B[:,ps]=-M[:d,fs].T%P
 assert np.all((M@B.T)%P==0)
 return B,d

def linear_constraints(l,Z):
 Ss=list(combinations(range(5),2));Ts=list(combinations(range(5),3));out=[];l=l.reshape(-1,len(Ts),8)
 for h,S in enumerate(Ss):
    Y=np.zeros((len(l),8,8),dtype=np.int64)
    for i in range(5):
        if i not in S:
            r=Ts.index(tuple(sorted((*S,i))));sg=(-1)**sum(x<i for x in S)
            Y+=sg*Z[i][None,:,None]*l[:,r,None,:]
    out.append(Y.reshape(-1,64))
 return np.concatenate(out,axis=0)%P

def square_span(B):
 d=len(B);M=B.reshape(d,8,8);rr=list(combinations(range(8),2));T=[]
 for i,j in rr:
    for p,q in rr:
        C=(M[:,i,p][:,None]*M[:,j,q][None,:]-M[:,i,q][:,None]*M[:,j,p][None,:])%P
        T.append([int(C[a,b]+(C[b,a] if a!=b else 0))%P for a in range(d) for b in range(a,d)])
 return rank(np.array(T,dtype=np.int64))

if __name__=='__main__':
 at=atoms();rg=np.random.default_rng(1181);records=[]
 p=Path('C-FMM-1176-MIXED-PACKET-COMMON-IMAGES-12.json');cases=[z['case'] for z in json.loads(p.read_text()) if z['certificate'] is None]
 for c in cases:
    T=at[c['atoms']].sum(axis=0);accepted=[];S={(0,1):[],(0,2):[],(1,2):[]};
    for i,j,k in permutations(range(3)):
        for _ in range(10):
            Z=rg.integers(-2,3,(5,8));K=mrec(T,(i,j,k),2,5,Z);C,r=null_basis(K.T)
            if r!=66:continue
            M=linear_constraints(C,Z);aa=tuple(sorted((i,k)));M=M if i<k else M.reshape(-1,8,8).transpose(0,2,1).reshape(-1,64);S[aa].append(M)
            accepted.append(dict(order=[i,j,k],projection=Z.tolist()))
    R=[]
    for a,M in S.items():
        if M:
            B,r=null_basis(np.concatenate(M,axis=0));assert len(B)>=8
            sq=square_span(B) if len(B)<18 else None
            R.append(dict(pair=a,dimension=len(B),minor_span=sq,full_quad_dim=math.comb(len(B)+1,2),basis=B.tolist()))
    print(c['mask'],[(z['pair'],z['dimension'],z['minor_span'],z['full_quad_dim']) for z in R],flush=True)
    records.append(dict(case=c,projections=accepted,pairspaces=R))
 Path('C-FMM-1181-MIXED-PACKET-PAIRSPACE-SCOUT.json').write_text(json.dumps(records,indent=2)+'\n')
