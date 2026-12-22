#!/usr/bin/env python3
"""Transfer rank-one physical masked input tapes to rank-two masks by exact Laurent pairspace."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import sys,argparse,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'astra-E'))
from fmm_F822_separated_mask_upper_replay import oriented_leaf

def add(v,u,x):
 for i,y in u.items():
    z=v.get(i,0)+x*y
    if z:v[i]=z
    else:v.pop(i,None)

def pair(b,c):
 Z=defaultdict(Q)
 for (i,p),(j,q) in product(b,c):Z[(p+q,i,j)]+=b[i,p]*c[j,q]
 return {k:x for k,x in Z.items() if x}

def basis(P,K):
 piv={}
 for i,z in enumerate(P):
    d=min(k[0] for k in z)
    for t in range(-d-K,-d+1):
        x={(p+t,a,b):u for (p,a,b),u in z.items() if p+t<=0};t0={(i,t):Q(1)}
        while x:
            j=min(x);c=x[j]
            if j not in piv:
                x={k:v/c for k,v in x.items()};t0={k:v/c for k,v in t0.items()};piv[j]=(x,t0);break
            l,s=piv[j];add(x,l,-c);add(t0,s,-c)
 return piv

def solve(P,y):
 y=y.copy();u={}
 while y:
    j=min(y);z=y[j]
    if j not in P:return None
    a,b=P[j];add(y,a,-z);add(u,b,z)
 return u

def brent(X):
 Z=defaultdict(Q)
 for T in X:
    for (a,e),(b,f),(c,g) in product(*T):
        if e+f+g<=0:Z[(a,b,c,e+f+g)]+=T[0][a,e]*T[1][b,f]*T[2][c,g]
 return {k:x for k,x in Z.items() if x}

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--width',type=int,default=3);a=pa.parse_args()
 t=a.width;X=oriented_leaf(t,0);base={(10*i+k,10*k+j,10*i+j,0):Q(1) for i,k,j in product(range(1,t+1),range(1,3),range(1,3)) if (i,k)!=(1,1)};assert brent(X)==base
 PP=[pair(b,c) for a,b,c in X];M={(0,11,11):Q(1),(0,12,12):Q(1)};records=[]
 p=basis(PP,12);print('width',t,'tape',len(X),'constant pairspan',len([j for j in p if j[0]==0]),flush=True)
 for extra in (None,(11,11),(12,12)):
    target=M.copy()
    if extra:target.pop((0,*extra))
    sol=solve(p,target)
    print('extra',extra,'solution',sol,flush=True)
    if sol is not None:
        Y=[[F.copy() for F in T] for T in X]
        for (i,e),v in sol.items():add(Y[i][0],{(22,e):Q(1)},-v)
        if extra:Y.append([{(22,0):Q(-1)},{(extra[0],0):Q(1)},{(extra[1],0):Q(1)}]);
        want=base.copy();add(want,{(22,b,c,0):x for (_,b,c),x in M.items()},-Q(1)); assert brent(Y)==want
        records.append(dict(extra=extra,rank=len(Y),coefficients=[(i,e,str(v)) for (i,e),v in sol.items()],terms=[[(i,e,str(x)) for (i,e),x in F.items()] for q in Y for F in q],group=3))
 Path(f'C-FMM-1188-WIDTH{t}-RANKTWO-MASK-PAIRSPACE.json').write_text(json.dumps(dict(width=t,old=len(X),dim=len([j for j in p if j[0]==0]),positive=records),indent=2)+'\n')
