#!/usr/bin/env python3
"""Finite super-relaxed valuation scout for merging two mirrored width-four 13-product tapes."""
import ast
from collections import defaultdict
from itertools import product,combinations
import argparse,json
from pathlib import Path
import numpy as np

def load():
    src=ast.parse(Path('fmm_C982_F747_koszul_upper_replay.py').read_text())
    vals={}
    for z in src.body:
        if isinstance(z,ast.Assign) and len(z.targets)==1 and isinstance(z.targets[0],ast.Name) and z.targets[0].id in ('As','Bs','Cs'):
            vals[z.targets[0].id]=ast.literal_eval(z.value)
    def T(s):return [tuple(map(int,t.split(","))) for t in s.split()]
    return [(T(a),T(b),[(j,e,s) for j,q in vals['Cs'].items() for i,e,s in T(q) if i==k+1])
            for k,(a,b) in enumerate(zip(vals['As'],vals['Bs']))]

def wedge(x,y):
    z=defaultdict(int)
    for (i,p,c),(j,q,d) in product(x,y):
        if i==j:continue
        z[min(i,j),max(i,j),p+q]+=c*d*(1 if i<j else -1)
    return [(i,j,p) for (i,j,p),c in z.items() if c]
def full(rng):
    X=np.array(list(product(range(-rng,rng+1),repeat=5)),dtype=np.int16).T
    G={"A":{},"B":{},"C":{}}
    U={j+1:X[j] for j in range(3)};U[4]=0
    K={1:X[3],2:0};V={1:X[4],2:0}
    for i,k in product(range(1,5),range(1,3)):G["A"][10*i+k]=U[i]+K[k];G["C"][10*i+k]=-U[i]-V[k]
    for k,j in product(range(1,3),repeat=2):G["B"][10*k+j]=-K[k]+V[j]
    return X,G
def run(rng):
    X,G=full(rng);N=X.shape[-1];T=load(); modes='ABC'
    def arr(z):
        return np.full(N,z,dtype=np.int16) if np.isscalar(z) else z
    def mini(Y):
        return np.minimum.reduce([arr(y) for y in Y]) if Y else arr(1000)
    E=defaultdict(int)
    for t in T:
        for (i,p,a),(j,q,b),(k,r,c) in product(*t):E[i,j,k,p+q+r]+=a*b*c
    residual=[(i,j,k,p) for (i,j,k,p),a in E.items() if p>0 and a]
    valid=mini([G["A"][i]+G["B"][j]+G["C"][k]+p for i,j,k,p in residual])>0
    assert valid.any()
    W=[[mini([G[m][i]+p for i,p,c in v]) for m,v in zip(modes,t)] for t in T]
    out=[]
    for i,j in combinations(range(len(T)),2):
        v=[]
        for l,m in enumerate('AB'):
            d=mini([G[m][a]+G[m][b]+p for a,b,p in wedge(T[i][l],T[j][l])])-W[i][l]-W[j][l]
            v.append(d)
        dB,dA=v
        # Exceptional a_i proportional gives dA=+infinity, convention cap 1000.
        P=-np.maximum(sum(W[i]),sum(W[j]))
        margin=np.minimum(dA+dB,2*dB)-2*P
        margin=np.where(valid,margin,-30000)
        ai=int(np.argmax(margin));mx=int(margin[ai])
        out.append(dict(pair=[i+1,j+1],margin=mx,weights=[int(c) for c in X[:,ai]],dA=int(dA[ai]),dB=int(dB[ai]),poles=[int(-sum(W[h])[ai]) for h in (i,j)]))
    out.sort(key=lambda d:d['margin'],reverse=True)
    print(N,int(valid.sum()),out[:8],flush=True)
    Path('C-FMM-1223-FULL-WIDTH8-PAIRED-SMIRNOV-VALUATION-SCOUT.json').write_text(json.dumps(dict(samples=N,valid=int(valid.sum()),pairs=len(out),fixtures=out),indent=2)+'\n')
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--radius',type=int,default=5);a=A.parse_args();run(a.radius)
