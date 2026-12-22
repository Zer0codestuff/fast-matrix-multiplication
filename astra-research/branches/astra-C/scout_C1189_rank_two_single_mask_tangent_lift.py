#!/usr/bin/env python3
"""Exact first-order Laurent lift of the physical rank-two mask direction at a rank-one masked tape."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product
import sys,argparse,json,random
from pathlib import Path
from scout_C1188_rank_two_single_mask_pairspace_transfer import oriented_leaf,add,solve

def val(F):return min((e for i,e in F),default=1000)

def exact(X,D=None):
 Z=defaultdict(Q)
 for i,T in enumerate(X):
    pairs=[]
    for j in range(3):pairs.append([(a,e,0,x) for (a,e),x in T[j].items()]+([] if D is None else [(a,e,1,x) for (a,e),x in D[i][j].items()]))
    for (a,e,h,x),(b,f,k,y),(c,g,l,z) in product(*pairs):Z[(h+k+l,a,b,c,e+f+g)]+=x*y*z
 return {k:x for k,x in Z.items() if x}

def make(X,t,s):
 cols=[]
 for i,T in enumerate(X):
    for k in range(3):
        u,v=(k+1)%3,(k+2)%3;lb=val(T[k])-s;ub=-val(T[u])-val(T[v]);
        if ub<lb:continue
        av=tuple(10*a+b for a,b in (product((1,2),repeat=2) if k==1 else product(range(1,t+1),(1,2))) if k!=0 or (a,b)!=(1,1))
        for a,p in product(av,range(lb,ub+1)):
            G=defaultdict(Q)
            for (b,q),(c,r) in product(T[u],T[v]):
                if p+q+r>0:continue
                two=[0]*3;two[k]=a;two[u]=b;two[v]=c;G[(p+q+r,*two)]+=T[u][b,q]*T[v][c,r]
            G={i:v for i,v in G.items() if v}
            if G:cols.append(((i,k,a,p),G))
 return cols

def kern(cols):
 P={}
 for i,G in cols:
    G=G.copy();c0={i:Q(1)}
    while G:
        k=min(G);g=G[k]
        if k not in P:
            P[k]=({a:z/g for a,z in G.items()},{a:z/g for a,z in c0.items()});break
        a,b=P[k];add(G,a,-g);add(c0,b,-g)
 return P

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--width',type=int,default=3);pa.add_argument('--shift',type=int,default=1);pa.add_argument('--loops',type=int,default=4);a=pa.parse_args()
 t=a.width;X=oriented_leaf(t,0);base=exact(X);m0=min(k[-1] for k in base if k[-1]>0);M={(0,22,11,11):Q(-1),(0,22,12,12):Q(-1)};mg={(22,11,11,0):Q(-1),(22,12,12,0):Q(-1)}
 out=[]; rng=random.Random(1189);cert=None
 for shift in range(a.shift+1):
    CC=make(X,t,shift);print('width',t,'shift',shift,'variables',len(CC),'baseline error',m0,flush=True)
    for it in range(a.loops):
        if it:rng.shuffle(CC)
        H=kern(CC);x=solve(H,M);print('it',it,'rank',len(H),'lift?',x is not None,flush=True)
        if x is None:break
        D=[[{} for _ in range(3)] for __ in X]
        for (i,k,j,p),v in x.items():D[i][k][j,p]=v
        Z=exact(X,D);assert {k[1:]:v for k,v in Z.items() if k[0]==1 and k[-1]<=0}==mg
        coeffs=[];success=None
        for h in range(4):
            good=[(q,v) for q,v in Z.items() if q[0]==h and (h!=0 or q[-1]>0) and (h!=1 or q[1:] not in mg)]
            mon=min((q[-1] for q,v in good),default=None);coeffs.append(mon)
        for jj in range(2,33):
            for ii in range(1,jj*m0):
                ss=Q(ii,jj)
                def wrong(k):h,aa,bb,cc,ex=k;flip=int(aa//10==1)-int(cc//10==1);return ex+ss*(h+flip)
                if all(wrong(k)>0 for k in Z if (k[0]!=0 or k[-1]>0) and (k[0]!=1 or k[1:] not in mg)):
                    success=ss;break
            if success is not None:break
        print('ordered minimums by derivative degree',coeffs,'slope',success,flush=True)
        out.append(dict(shift=shift,it=it,variables=len(CC),rank=len(H),support=len(x),ordered_min=coeffs,slope=str(success) if success is not None else None))
        if success is not None:
            cert=dict(slope=str(success),terms=[[(i,e,str(v)) for (i,e),v in F.items()] for q in X for F in q],deriv=[[(i,e,str(v)) for (i,e),v in F.items()] for q in D for F in q],group=3);break
    if cert is not None:break
 Path(f'C-FMM-1189-WIDTH{t}-RANKTWO-MASK-LINEARIZED.json').write_text(json.dumps(dict(width=t,tests=out,certificate=cert),indent=2)+'\n')
