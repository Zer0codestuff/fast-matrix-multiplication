#!/usr/bin/env python3
"""One factor modified per gate ⇒ no high powers in mask direction σ. Exact modular scout."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product
import sys,argparse,json,random,time
from pathlib import Path
from scout_C1189_rank_two_single_mask_tangent_lift import oriented_leaf,make,exact

def madd(v,u,t,p):
 for i,y in u.items():
    z=(v.get(i,0)+t*y)%p
    if z:v[i]=z
    else:v.pop(i,None)

def constrain(cols,mode,p,target):
 P={}
 for i,G in cols:
    if i[1]!=mode[i[0]]:continue
    G=G.copy();c0={i:1}
    while G:
        k=min(G);g=G[k]
        if k not in P:
            h=pow(g,-1,p);P[k]=({a:z*h%p for a,z in G.items()},{a:z*h%p for a,z in c0.items()});break
        a,b=P[k];madd(G,a,-g,p);madd(c0,b,-g,p)
 Y=target.copy();u={}
 while Y:
    k=min(Y);v=Y[k]
    if k not in P:return None,len(P),k
    a,b=P[k];madd(Y,a,-v,p);madd(u,b,v,p)
 return u,len(P),None

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=101);pa.add_argument('--seconds',type=int,default=23);pa.add_argument('--shift',type=int,default=2);a=pa.parse_args()
 X=oriented_leaf(4,0);p=a.p;CC=make(X,4,a.shift);num=len(X)
 def m(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
 CC=[(i,{k:m(x) for k,x in G.items() if m(x)}) for i,G in CC]
 target={(0,22,11,11):p-1,(0,22,12,12):p-1};seen=set(); best=[]; count=0;worst=Counter();rg=random.Random(1190);beg=time.monotonic()
 while time.monotonic()-beg<a.seconds:
    if count==0:mode=(0,)*num
    elif count<=22:mode=tuple((1+(count%2)) if j==(count-1)//2 else 0 for j in range(num))
    else:
        mode=tuple(rg.choices(range(3),(6,2,2))[0] for _ in range(num))
    if mode in seen:continue
    seen.add(mode);count+=1
    x,r,k=constrain(CC,mode,p,target);worst[k]+=1
    if x is None:continue
    D=[[{} for _ in range(3)] for __ in X]
    for (i,k,j,e),v in x.items():D[i][k][j,e]=v
    PX=[[{k:m(v) for k,v in F.items() if m(v)} for F in q] for q in X];T=exact(PX,D);expect={(22,11,11,0):p-1,(22,12,12,0):p-1};assert {k[1:]:v%p for k,v in T.items() if k[0] and v%p}==expect
    best.append(dict(mode=mode,coefficients=[(i,k,j,e,v) for (i,k,j,e),v in x.items()],group=3));print('CANDIDATE',mode,len(x),flush=True);break
 Path(f'C-FMM-1190-WIDTH4-RANKTWO-SINGLE-LEG-P{p}.json').write_text(json.dumps(dict(modulus=p,shift=a.shift,tests=count,reasons=[(k,v) for k,v in worst.most_common(10)],matches=best),indent=2)+'\n')
 print('tested',count,'matches',len(best),flush=True)
