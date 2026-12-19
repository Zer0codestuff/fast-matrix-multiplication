"""Rank-preserving exact mixed-side substitutions across fixed first-factor groups."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
from fractions import Fraction as F
from random import Random
from math import lcm
import time,json,sys
from flint import fmpq_mat,nmod_mat,fmpq
from sympy import Matrix
import numpy as np
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,try_column,replay,actual,sha
p=Path(__file__).parent;D=p.parent/'astra-D';mod=65521

def rational_cast(z):return int(z.numerator)*pow(int(z.denominator),-1,mod)%mod

def operators(M,U,Pr,fit):
 J=[rankfactor(V)for V in M];k=[L.ncols()for L,R in J];d0,d1=M[0].nrows(),M[0].ncols();s0=U.nrows();O=[]
 for h,(L,R) in enumerate(J):
    V=[[],[]];z=[(j,U[j,h])for j in range(s0)if U[j,h]]
    for t in (0,1):
       for i,x in product(range(k[h]),fit[t][h]):
          C0=({(x,y):R[i,y]for y in range(d1)if R[i,y]}if t==0 else {(y,x):L[y,i]for y in range(d0)if L[y,i]});V[t].append(((h,t,i,x),{(j*d0+a)*d1+b:u*v for j,u in z for (a,b),v in C0.items()}))
    O.append(V)
 return J,k,O

def attempt(M,U,Pr,fit,patterns,findall):
 J,k,O=operators(M,U,Pr,fit);base=sum(Pr[g][v]for g,v in enumerate(k));seen={};n0=M[0].nrows();n1=M[0].ncols();candidates=Counter();win=None;Qbest=base
 for serial,mask in enumerate(patterns):
    specs=[];CC=[]
    for h in range(len(M)):
       for x,y in O[h][mask>>h&1]:specs.append(x);CC.append(y)
    W=sorted(set(x for S in CC for x in S));Z={x:i for i,x in enumerate(W)};d=len(CC);K=np.zeros((len(W),d),dtype=np.int32)
    for j,S in enumerate(CC):
       for i,v in S.items():K[Z[i],j]=rational_cast(v)
    P=nmod_mat(K.tolist(),mod);rank=P.rank();null0=d-rank;candidates['tested']+=1
    if not null0:continue
    candidates['modular nonempty']+=1;Rf=fmpq_mat(len(W),d)
    for j,S in enumerate(CC):
       for i,v in S.items():Rf[Z[i],j]=v
    Kq=null(Rf);m=Kq.ncols();
    if not m:continue
    candidates['Q nonempty']+=1;candidates['largest kernel']=max(candidates['largest kernel'],m)
    if serial%30==0:print('at',serial,'raw',d,'rows',len(W),'kernel',m,flush=True)
    colsel={s:j for j,s in enumerate(specs)}
    for h,(L,R)in enumerate(J):
     q=k[h];d0=mask>>h&1
     if not q:continue
     spans=[(1,)]if q==1 else [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1)]
     for v in spans:
        t0=R.ncols()if d0 else L.nrows();H=fmpq_mat(t0,m);w=fmpq_mat(t0,1)
        for x,e in product(range(t0),range(q)):
           w[x,0]-=v[e]*(R[e,x]if d0 else L[x,e]);j=colsel.get((h,d0,e,x))
           if j is not None and v[e]:
              for s in range(m):H[x,s]+=v[e]*Kq[j,s]
        if not any(w.entries()):continue
        a=try_column(H,w)
        if a is None:continue
        v0=fmpq_mat(m,1)
        for j,x in a:v0[j,0]=x
        dy=Kq*v0;assert Rf*dy==fmpq_mat(Rf.nrows(),1);A=[fmpq_mat(x.tolist())for x,y in J];B=[fmpq_mat(y.tolist())for x,y in J]
        for l,(g,d,i,j)in enumerate(specs):
           val=dy[l,0]
           if d:B[g][i,j]+=val
           else:A[g][j,i]+=val
        V=[a*b for a,b in zip(A,B,strict=True)];ranks=[T.rank()for T in V];assert ranks[h]<q and all(x<=y for x,y in zip(ranks,k));cost=sum(Pr[g][v]for g,v in enumerate(ranks));assert cost<base;replay(U,M,V);candidates['success']+=1
        if cost<Qbest:
          Qbest=cost;win=(V,dict(pivot=h,mask=mask,pattern=serial,direction=list(v),old=base,rank=cost,before=k,after=ranks,kernel_dim=m,delta=[(list(specs[j]),str(y))for j,y in enumerate(dy.entries())if y]));print('positive',base,cost,h,serial,m,q,ranks[h],flush=True)
          if not findall:return win,candidates
 return win,candidates

def run(npatterns):
 t0=time.time();dim,f,N,Q,W,_=source();J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f3770-add1.json').read_text());z=min(J['results'],key=lambda t:t['rank']);r=J['axis_cut'];Ga,Gb=[C(Matrix(g).tolist())for g in J['axes']];Ia,Ib=Ga.inv(),Gb.inv();aw,bw,_=J['widths'];raw=[(Ia*N[i][0]*Gb)/W[i]for i,j in Q];U=fmpq_mat([[A.entries()[i]for A in raw]for i in range(8)]);H=native_axes([*J['axes'],z['gauge']],N,Q,J['widths']);B0=fmpq_mat([[Ib[i,j]if x==y else 0 for j,y in product(range(4),range(r))]for i,x in product(range(4),range(r))]);C0=fmpq_mat([[Ga[i,j]if x==y else 0 for y,j in product(range(r),range(2))]for x,i in product(range(r),range(2))]);B1=B0.inv();C1=C0.inv();V=[];Fit=[[],[]];Price=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));Pr=[];n=J['shape'][2]//7
 for (L,R),q0,(a,b),A in zip(z['factorization'],z['new_ranks'],H,raw,strict=True):
    M=(B0*C(L))*(C(R)*C0)if q0 else fmpq_mat(4*r,r*2);V.append(M);ac=max(aw[i]for i in range(2)if any(A[i,k]for k in range(4)));bc=max(bw[i]for i in range(4)if any(A[k,i]for k in range(2)));Fit[0].append([i*r+j for i,j in product(range(4),range(r))if not b<min(bc,bw[i])]);Fit[1].append([j*2+i for j,i in product(range(r),range(2))if not a<min(ac,aw[i])]);Pr.append([Price[tuple(sorted((a,b,2*n+h)))]for h in range(3)]);
 assert sum(Pr[i][v.rank()]for i,v in enumerate(V))==z['rank'];Q0=V.copy();rng=Random(42350);patterns=list(dict.fromkeys((0,(1<<23)-1, *(1<<j for j in range(23)), *((1<<23)-1-(1<<j)for j in range(23)), *(rng.getrandbits(23)for _ in range(npatterns)))));records=[];reports=[]
 for _ in range(3):
    win,counts=attempt(V,U,Pr,Fit,patterns,False);reports.append(counts);print('round',counts,time.time()-t0,flush=True)
    if win is None:break
    V,x=win;records.append(x)
 replay(U,Q0,V);result=dict(shape=J['shape'],from_basis=z['basis'],old=z['rank'],rank=sum(Pr[i][v.rank()]for i,v in enumerate(V)),reports=reports,patterns=len(patterns),seconds=time.time()-t0,witnesses=records)
 if records:
    result['new_raw_factorization']=[(sha(A),sha(B))for A,B in [rankfactor(B1*M*C1)for M in V]]
 (p/f'F41-MIXED-SIDE-HIGH-KERNEL-n{npatterns}.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items()if k!='new_raw_factorization'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
