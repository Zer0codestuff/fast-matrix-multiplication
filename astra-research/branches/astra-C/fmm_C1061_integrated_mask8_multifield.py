#!/usr/bin/env python3
"""Integrated 22+4 above the F822 separated mask, literal Laurent cross flips."""
from pathlib import Path
import sys,json,time
from random import Random
from itertools import product,combinations
from collections import defaultdict
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'astra-E'))
from F757_verify_width6_geometric_upper19 import X11,transpose_factor
from F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT import rank1, tensor, sum_tensors

import F763_integral_corner_LAURENT_JET_SCOUT as S
from F796_WIDTH8_DOUBLE13_CROSSED_FLIP import canon,transform,statekey,normal
p=int(sys.argv[1]);charts=int(sys.argv[2]);steps=int(sys.argv[3])
R=Random(104606)
def mod(F,p):
 return {k:x for k,v in F.items() if (x:=v.numerator*pow(v.denominator,-1,p)%p)}
if p==7:
    J=json.loads(Path("C-FMM-994-width6-border19-F7.json").read_text())
    old=[tuple({(a,e):v for a,e,v in f} for f in t) for t in J["terms"][:11]]
else:
    old=[tuple(mod(F,p)for F in q) for q in [(transpose_factor(A),C,B)for A,B,C in X11]]
leaf2=[(c,transpose_factor(b),a) for a,b,c in old]
extra1=[({(11,0):1},{(10+j,0):1},{(10+j,0):1})for j in (1,2)]
extra2=[({(10+i,0):1},{(10*i+1,0):1},{(11,0):1})for i in (1,2)]
X0=old+extra1; X1=leaf2+extra2
T={(10*w+i,10*i+j,10*w+j,0):1 for w in range(1,9)for i,j in product((1,2),repeat=2)}
ident=(1,0,0,1)
gl=[z for z in product((-1,0,1),repeat=4) if (z[0]*z[3]-z[1]*z[2])%p and next(x for x in z if x)!=-1]
ids=[(ident,ident,1,1)]
while len(ids)<charts:
    u=(R.choice(gl),R.choice(gl),R.choice((1,1,2)),R.choice((1,1,-1,2)))
    if u not in ids:ids.append(u)
def sides(f):return {j//10>4 for j,e in f}
def cand(Z):
    for q in range(3):
        F=[normal(t[q],p) for t in Z]
        other=[s for s in range(3) if s!=q]
        A,B=other
        G=defaultdict(list)
        for i,(v,h,g)in enumerate(F):
            key=tuple(sorted((j,x)for (j,e),x in g.items()if e==0))
            G[key].append(i)
        for g in G.values():
            for i,j in combinations(g,2):
                phys=0 if q!=0 else 2
                if len(sides(Z[i][phys])|sides(Z[j][phys]))<2:continue
                for ii,jj in [(i,j),(j,i)]:
                    k,l=F[ii][2],F[jj][2]
                    diff=min((b[1] for b in k.keys()|l.keys() if k.get(b,0)!=l.get(b,0)),default=999)
                    d=-S.val(Z[jj][A])-F[jj][0]-S.val(Z[ii][B])
                    for shift in range(max(-6,d-diff+1),min(5,d)+1):
                        ls=[1,p-1]
                        for qa,(u,v) in enumerate([(ii,jj),(jj,ii)]):
                            s=[A,B][qa]
                            f,g=Z[u][s],Z[v][s]
                            e=shift+(F[jj][0]-F[ii][0] if qa==0 else 0)
                            if S.val(g)+e!=S.val(f):continue
                            keys=[j for j,z in f if z==S.val(f)]
                            for j in keys[:2]:
                                h=g.get((j,S.val(g)),0)
                                if h:
                                    k=-f[j,S.val(f)]*pow(h,-1,p)
                                    if qa==0: k=k*F[ii][1]*pow(F[jj][1],-1,p)
                                    else:k=-k
                                    if k%p not in ls:ls.append(k%p)
                        for lam in ls:
                            y=[list(t)for t in Z]
                            y[ii][A]=y[ii][A].copy();y[jj][B]=y[jj][B].copy()
                            S.add(y[ii][A],Z[jj][A],lam*F[jj][1]*pow(F[ii][1],-1,p)%p,p,shift+F[jj][0]-F[ii][0])
                            S.add(y[jj][B],Z[ii][B],-lam,p,shift)
                            yield canon(y,p),(q,ii,jj,lam,shift,diff)
def snap(Z,ch,mov,how):
    assert S.brent(Z,p)==T and len(Z)<26
    file=f'C-FMM-1046-full8-r{len(Z)}-p{p}.json'
    with open(file,'w')as f:json.dump({'p':p,'chart':ch,'moves':mov,'how':how,'terms':[[[(j,e,v)for (j,e),v in a.items()]for a in term]for term in Z]},f)
    print("FOUND and reverified",file,flush=True)
    sys.exit(0)
def collapses(Tape):
    U=[tensor(t,p) for t in Tape]
    lead=[[tuple(sorted((j,x) for (j,e),x in normal(f,p)[2].items() if e==0)) for f in q] for q in Tape]
    n=len(Tape)
    for i,j in combinations(range(n),2):
        if not any(lead[i][k]==lead[j][k]for k in range(3)):continue
        X=rank1(sum_tensors([U[i],U[j]],p),p)
        if X is not None:yield [t for k,t in enumerate(Tape)if k not in (i,j)]+([X]if any(X)else []),(i,j)
n0=n1=0
for h,ch in enumerate(ids):
    Z=canon(X0+transform(X1,*ch,p),p)
    assert S.brent(Z,p)==T and len(Z)==26
    n0+=1
    bag=[(Z,[])]
    visited={statekey(Z)}
    if not h or h%6==0:
        for A,aux in S.eliminations(Z,p,0):
            if len(A)<26:snap(A,ch,[],aux)
    # Explore mixed-support charts; first-order flips that cancel must obey exact grade.
    for j in range(steps):
        if not bag:break
        Y,m=bag[j%len(bag)]
        cc=list(cand(Y))
        if not cc:continue
        R.shuffle(cc)
        for A,q in cc[:1+(j<2)]:
            k=statekey(A)
            if k in visited:continue
            visited.add(k);n1+=1
            if len(A)<26:
                if S.brent(A,p)==T:snap(A,ch,m+[q],'dead-term')
                raise RuntimeError("flip failed exact replay")
            assert S.brent(A,p)==T
            for W,aux in S.eliminations(A,p,0):
                if len(W)<26:snap(W,ch,m+[q],aux)
            if j<3 or n1%5==0:
                for W,aux in collapses(A):
                    if len(W)<26:snap(W,ch,m+[q],('pair-sum',aux))
            if len(bag)<10:bag.append((A,m+[q]))
            else:bag[1+R.randrange(len(bag)-1)]=(A,m+[q])
    if not h or h%10==0:print("chart",h,"states",n1,flush=True)
print("bounded negative",p,n0,n1,flush=True)
