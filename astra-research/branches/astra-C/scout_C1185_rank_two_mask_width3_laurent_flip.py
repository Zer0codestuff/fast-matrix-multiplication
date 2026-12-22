#!/usr/bin/env python3
"""Local only: exact rank-two single cut of BCLR width3, rank9 upper and bounded rank8 scouts."""
from collections import defaultdict
from itertools import permutations, product, combinations
from heapq import nsmallest
from pathlib import Path
import sys,argparse,random,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'astra-E'))
from F770_width6_allchar_BCLR_cross_jet_scout import X10
import F763_integral_corner_LAURENT_JET_SCOUT as S

def project(F):
 out=defaultdict(int)
 for (i,d),x in F.items():out[(12 if i==21 else i,d)]+=(-x if i==21 else x)
 return {k:x for k,x in out.items() if x}

def exact_brent(X,target=None):
 actual=defaultdict(int)
 for T in X:
    for (ia,da),(ib,db),(ic,dc) in product(*T):
        if da+db+dc<=0:actual[(ia,ib,ic,da+db+dc)]+=T[0][ia,da]*T[1][ib,db]*T[2][ic,dc]
 return {k:x for k,x in actual.items() if x}

def mk():
 X=[[project(A),B.copy(),C.copy()] for A,B,C in X10 if project(A)]
 raw=defaultdict(int)
 for i,k,j in product(range(1,4),range(1,3),range(1,3)):
    a=10*i+k;raw[(12 if a==21 else a,10*k+j,10*i+j,0)]+=(-1 if a==21 else 1)
 true={k:x for k,x in raw.items() if x}; assert len(X)==9 and exact_brent(X)==true
 return X,true

def gauge(X,p):
 out=[]
 for F0,F1,F2 in X:
    T=[F0.copy(),F1.copy(),F2.copy()]
    if S.dead(T):continue
    vals=[S.val(u) for u in T];total=sum(vals)
    lead=next(x for (x,e) in sorted(T[0]) if e==vals[0]);lead1=next(x for (x,e) in sorted(T[1]) if e==vals[1]);
    z=T[0][lead,vals[0]];w=T[1][lead1,vals[1]]
    out.append([{(i,e-vals[k]+(total if k==2 else 0)):a*(pow(z,-1,p) if k==0 else pow(w,-1,p) if k==1 else z*w)%p for (i,e),a in T[k].items() if e-vals[k]<=-total} for k in range(3)])
 return [T for T in out if not S.dead(T)]

def key(X):return tuple(sorted(tuple(tuple(sorted(F.items())) for F in T) for T in X))

def moves(X,p,rng):
 for i,j in permutations(range(len(X)),2):
    for a,b,c in permutations(range(3)):
        valA=S.val(X[i][a]);valB=S.val(X[j][a]); coeffs=[u for (u,e) in X[i][a] if e==valA and (u,valB) in X[j][a]]
        if not coeffs:continue
        ca=min(coeffs);av=X[i][a][ca,valA];bv=X[j][a][ca,valB];u=av*pow(bv,-1,p)%p
        D=S.shifted(X[j][a],valA-valB);D={k:u*v%p for k,v in D.items()};S.add(D,X[i][a],-1,p);sD=S.val(D)
        for s in (-1,0,1):
            v0=S.val(X[j][b])+s+S.val(X[i][c])+sD
            if v0<=0:continue
            # Make A_i and A_j have equal leading normalizations in the formal flip.
            Y=[[F.copy() for F in T] for T in X]
            for k in list(Y[j][a]):Y[j][a][k]=Y[j][a][k]*u%p
            Y[j][a]=S.shifted(Y[j][a],valA-valB)
            Y[j][b]=S.shifted({k:v*pow(u,-1,p)%p for k,v in Y[j][b].items()},valB-valA)
            # After the gauge, error is precisely first-factor difference × other two.
            v0=S.val(Y[j][b])+s+S.val(Y[i][c])+sD
            if v0<=0:continue
            ws=[1,p-1]
            for (h,e),z in Y[i][b].items():
                d=Y[j][b].get((h,e-s));
                if d:ws.append(-z*pow(d,-1,p)%p)
            for (h,e),z in Y[j][c].items():
                d=Y[i][c].get((h,e-s));
                if d:ws.append(z*pow(d,-1,p)%p)
            for w in set(ws):
                Q=[[F.copy() for F in T] for T in Y];S.add(Q[i][b],Q[j][b],w,p,s);S.add(Q[j][c],Q[i][c],-w,p,s)
                yield gauge(Q,p),(i,j,a,b,c,s,w)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=101);pa.add_argument('--depth',type=int,default=5);pa.add_argument('--beam',type=int,default=128);a=pa.parse_args()
 X,Q=mk();print('RANK9 integer exact',len(Q),'constant entries',flush=True)
 Path('C-FMM-1185-WIDTH3-RANKTWO-MASK-UPPER9.json').write_text(json.dumps(dict(terms=[[[i,e,int(x)] for (i,e),x in F.items()] for t in X for F in t],group=3,target=[(*k,x) for k,x in Q.items()]),indent=2)+'\n')
 p=a.p;X=gauge([[S.mod(F,p) for F in T] for T in X],p);truth={k:x%p for k,x in Q.items()};assert S.brent(X,p)==truth
 states=[(X,[])];seen={key(X)};rg=random.Random(1185);nt=0
 for d in range(a.depth):
    nxt=[]
    for X,h in states:
        for Z,m in moves(X,p,rg):
            k=key(Z)
            if k in seen:continue
            seen.add(k);nt+=1
            if S.brent(Z,p)!=truth:continue
            cc=[(Z,[])];cc+=list(S.eliminations(Z,p,0))
            for Y,u in cc:
                if len(Y)<9:
                    assert S.brent(Y,p)==truth
                    print('CANDIDATE',p,len(Y),h+[m],u,flush=True)
                    Path(f'C-FMM-1185-WIP-WIDTH3-RANK8-P{p}.json').write_text(json.dumps(dict(terms=[[[i,e,int(x)] for (i,e),x in F.items()] for t in Y for F in t],group=3,history=h+[m],final=u),indent=2)+'\n');raise SystemExit
            score=sum(len(F) for T in Z for F in T)+.1*sum(max(0,-S.val(T[2])) for T in Z)
            nxt.append((score,rg.random(),Z,h+[m]))
    states=[(Z,h) for q,r,Z,h in nsmallest(a.beam,nxt,key=lambda q:q[:2])];print('depth',d+1,'edges',nt,'queue',len(nxt),'selected',len(states),flush=True)
