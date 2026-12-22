#!/usr/bin/env python3
"""Exact order-preserving GL diagonal gauges and primitive rank-two moving cut for width3/4."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product,combinations
from pathlib import Path
import argparse, contextlib, io, json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'astra-E'))
from F770_width6_allchar_BCLR_cross_jet_scout import X10
with contextlib.redirect_stdout(io.StringIO()):
 from fmm_C982_F747_koszul_upper_replay import As,Bs,Cs,triples


def x13():
 D=[{} for _ in As]
 for j,q in Cs.items():
    for i,d,v in triples(q):D[i-1][j,d]=v
 return [[{(i,d):x for i,d,x in triples(a)},{(i,d):x for i,d,x in triples(b)},d] for a,b,d in zip(As,Bs,D)]

def gauge(X,W,V,U):
 def weight(m,i):
    a,b=divmod(i,10)
    return (W[a]-V[b] if m==0 else V[a]-U[b] if m==1 else U[b]-W[a])
 return [[{(i,e+weight(m,i)):x for (i,e),x in T[m].items()} for m in range(3)] for T in X]

def brent(X):
 Z=defaultdict(int)
 for T in X:
    for (a,e),(b,f),(c,g) in product(*T):Z[(a,b,c,e+f+g)]+=T[0][a,e]*T[1][b,f]*T[2][c,g]
 return {k:x for k,x in Z.items() if x}

def val(F):return min((e for i,e in F),default=10000)

def leadrank(F,t):
 g=val(F);v=[[F.get((10*i+j,g),0) for j in (1,2)] for i in range(1,t+1)];
 return 2 if any(a*d!=b*c for ((a,b),(c,d)) in combinations(v,2)) else int(any(a or b for a,b in v))

def crop(X,k,ax):
 F=X[k][ax];g=val(F);ip=min(i for i,e in F if e==g);fp=F[ip,g];Y=[]
 P={(i,e-g):x for (i,e),x in F.items()}; P0={i:x for (i,e),x in P.items() if not e}
 for T in X:
    G=defaultdict(int); R=T[ax]
    for (i,e),x in R.items():
        for (h,j),y in P.items():
            if i==ip:G[h,e+j]-=x*y
            if h==ip:G[i,e+j]+=x*y
    G={k:x for k,x in G.items() if x}
    new=[O.copy() if j!=ax else G for j,O in enumerate(T)]
    if sum(val(A) for A in new)<=0:Y.append(new)
 return Y,ip,fp,P0

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--width',type=int,default=3);pa.add_argument('--w',type=int,default=4);a=pa.parse_args()
 t=a.width;X=X10 if t==3 else x13(); tar={(10*i+k,10*k+j,10*i+j,0):1 for i,k,j in product(range(1,t+1),range(1,3),range(1,3))};R=brent(X);assert {k:x for k,x in R.items() if k[-1]<=0}==tar
 E=[k for k in R if k[-1]>0];hist=Counter();best=len(X)+1;cert=None
 for E0 in product(range(-a.w,a.w+1),repeat=t+1):
    W=(0,0)+E0[:t-1];V=(0,0,E0[-2]);U=(0,0,E0[-1]);
    if any(e + W[a//10]-V[a%10]+V[b//10]-U[b%10]+U[c%10]-W[c//10]<=0 for a,b,c,e in E):continue
    hist['gauge']+=1;G=gauge(X,W,V,U);
    for i,ax in product(range(len(G)),(0,2)):
        if leadrank(G[i][ax],t)!=2:continue
        hist['rank2']+=1; Z,p,ss,L=crop(G,i,ax);
        if len(Z)<best:
            ZZ=brent(Z);T=defaultdict(int)
            for k,x in tar.items():
                k0=list(k);T[k]+=x*ss
                if k[ax]==p:
                    for h,v in L.items():k0[ax]=h;T[tuple(k0)]-=x*v
            assert {k:x for k,x in ZZ.items() if k[-1]<=0}=={k:x for k,x in T.items() if x}
            best=len(Z);cert=dict(width=t,rank_upper=best,gauge=E0,axis=ax,cut_term=i,pivot=p,leading_cut=L,terms=[[[i,e,int(x)] for (i,e),x in F.items()] for q in Z for F in q],group=3)
            print('best',best,E0,ax,i,p,L,flush=True)
    if best<=3*t-1:break
 print('END',t,hist,best,flush=True)
 Path(f'C-FMM-1186-WIDTH{t}-SINGLE-RANKTWO-GAUGES.json').write_text(json.dumps(dict(width=t,test_w=a.w,census=dict(hist),best=cert),indent=2)+'\n')
