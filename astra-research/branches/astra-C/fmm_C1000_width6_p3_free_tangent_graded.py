#!/usr/bin/env python3
"""Graded two free tangent pairs plus seven regular summands, F3 corner scout."""
import itertools
from random import Random
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
import sys,json
import numpy as np
with redirect_stdout(StringIO()):
 import fmm_C995_width6_p3_polarjets as J
p=int(sys.argv[1])if len(sys.argv)>1 else 3
assert p==3
trials=int(sys.argv[2])if len(sys.argv)>2 else 10000
rng=Random(10003)
dim=(7,8,4)
A=sorted({10*i+j for i in range(1,3)for j in range(1,5)}-{11})
B=[10*i+j for i in range(1,5)for j in range(1,3)]
C=[10*i+j for i in range(1,3)for j in range(1,3)]
ids=(A,B,C)
weights=({i:(-2,-2,1,0)[i%10-1]for i in A},dict(zip(B,[2,4,2,4,-1,1,0,2])),{i:(0,-2)[i%10-1]for i in C})
idx=np.array([xyz for xyz in itertools.product(*(range(d)for d in dim))
            if sum(weights[k][ids[k][xyz[k]]]for k in range(3))<=0],dtype=np.int16)
target=np.array([int((i,j,k)[0]%10==(i,j,k)[1]//10 and i//10==k//10 and j%10==k%10)
                  for i,j,k in [tuple(ids[s][h[s]]for s in range(3))for h in idx]],dtype=np.int16)
I=idx.T
T=len(target)
EYE=[np.eye(d,dtype=np.int16)[I[k]]for k,d in enumerate(dim)]
print("constraints",T,"target nonzeros",sum(target),flush=True)

def red_vec(T):
 return [np.asarray([J.mod(F.get((i,weights[k][i]),0))for i in L],dtype=np.int16) for k,(L,F)in enumerate(zip(ids,T))]
def rngvec(k):return np.asarray([rng.randrange(3)for _ in range(dim[k])],dtype=np.int16)
def initbase():
    u,Y=J.pnormpair(2,4,(12,-2),(41,0))
    v,W=J.pnormpair(3,8,(13,1),(41,0))
    R=[red_vec(J.prim(j)[0])for j in (1,5,7,9,6,10,11)]
    return [red_vec(u),red_vec(Y),red_vec(v),red_vec(W)]+R
with redirect_stdout(StringIO()):base=initbase()
N=len(base)
assert N==11
def kernel_rows(state,mode):
    a,b=[k for k in range(3)if k!=mode]
    V=[s[a][I[a]]*s[b][I[b]]%3 for s in state]
    V[0]=(state[1][a][I[a]]*state[0][b][I[b]]+state[0][a][I[a]]*state[1][b][I[b]])%3
    V[1]=state[0][a][I[a]]*state[0][b][I[b]]%3
    V[2]=(state[3][a][I[a]]*state[2][b][I[b]]+state[2][a][I[a]]*state[3][b][I[b]])%3
    V[3]=state[2][a][I[a]]*state[2][b][I[b]]%3
    return np.concatenate([w[:,None]*EYE[mode]for w in V],axis=1)
def lin(M,RHS,rand=False):
    if rand:
        order=np.random.default_rng(rng.getrandbits(30)).permutation(len(RHS))
        M=M[order,:];RHS=RHS[order]
    else:M=M.copy();RHS=RHS.copy()
    rows,cols=M.shape
    r=0;piv=[]
    for j in range(cols):
        P=np.flatnonzero(M[r:,j])
        if not len(P):continue
        k=int(P[0])+r
        if k!=r:
            M[[k,r]]=M[[r,k]];RHS[[k,r]]=RHS[[r,k]]
        if M[r,j]==2:M[r]=M[r]*2%3;RHS[r]=RHS[r]*2%3
        c=M[r+1:,j].copy()
        M[r+1:]=(M[r+1:]-c[:,None]*M[r,None])%3
        RHS[r+1:]=(RHS[r+1:]-c*RHS[r])%3
        piv.append(j);r+=1
        if r==rows:break
    z=np.zeros(cols,dtype=int)
    if rand:
        free=np.ones(cols,dtype=bool);free[piv]=False
        z[free]=[rng.randrange(3)for _ in range(np.count_nonzero(free))]
    for i,j in reversed(list(enumerate(piv))):
        z[j]=(RHS[i]-M[i,j+1:]@z[j+1:])%3
    return z.astype(np.int16),r

def score(s):
    v=np.concatenate([q[0]for q in s])
    R=(kernel_rows(s,0)@v-target)%3
    return np.count_nonzero(R)
best=999
beststate=base
archive=[(score(base),base)]
for tr in range(trials):
    if tr==0:S0=[[a.copy()for a in item]for item in base]
    elif tr%15==0:S0=[[rngvec(k)for k in range(3)]for _ in range(N)]
    else:
        z = archive[rng.randrange(len(archive))][1] if tr%3 else beststate
        S0=[[a.copy()for a in item]for item in z]
        for j in range(1+tr%7):
            k=rng.randrange(3);i=rng.randrange(N);v=rng.randrange(len(S0[i][k]))
            S0[i][k][v]=(S0[i][k][v]+1+rng.randrange(2))%3
    sw=rng.sample(range(3),3)
    for it,mode in enumerate(sw*2):
        M=kernel_rows(S0,mode)
        out,rank=lin(M,target,rand=(tr>0 and (tr%4==0 or it>2)))
        assert len(out)==N*dim[mode]
        r=np.count_nonzero((M@out-target)%3)
        for i,b in enumerate(np.split(out,N)):S0[i][mode]=b
        if r<best:
            best=r;beststate=[[a.copy()for a in item]for item in S0]
            print("best residual",r,"linear rank",rank,"trial",tr,"mode",mode,flush=True)
            with open("C-FMM-1000-width4-corner-F3-best-state.json","w") as f:
                json.dump({"score":int(r),"state":[[a.tolist()for a in q]for q in S0]},f)
        if r<=best+3 and it%2==0:
            archive.append((r,[[a.copy()for a in item]for item in S0]))
            if len(archive)>50:archive=sorted(archive,key=lambda q:q[0])[:20]
        if r==0:
            print("FOUND",tr,mode,"graded width4 corner char3 with 2 tangent pairs and 7 regular")
            sys.exit(0)
    if tr>0 and tr%2000==0:print("PROGRESS",tr,best,flush=True)
print("NONE IN SCOPE",best)
