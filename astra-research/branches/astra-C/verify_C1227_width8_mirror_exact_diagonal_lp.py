#!/usr/bin/env python3
"""Exact rational feasibility of the open-margin centered mirror criterion, all diagonal gauges."""
from collections import defaultdict, Counter
from itertools import product, permutations
from math import gcd
from functools import reduce
from pathlib import Path
import json
from scout_C1223_width8_paired_smirnov_polar_centers import load,wedge

def add(*a):return tuple(map(sum,zip(*a)))
def neg(a):return tuple(-x for x in a)
def scale(a,h):return tuple(h*x for x in a)
def sub(a,b):return add(a,neg(b))
def vec(i):return tuple(int(i==j) for j in range(6))
z=scale(vec(5),0); t=vec(5)
def weights():
    G={"A":{},"B":{},"C":{}}
    U={j+1:vec(j) for j in range(3)}; U[4]=z
    K={1:vec(3),2:z};V={1:vec(4),2:z}
    for i,k in product(range(1,5),range(1,3)):G["A"][10*i+k]=add(U[i],K[k]);G["C"][10*i+k]=neg(add(U[i],V[k]))
    for k,j in product(range(1,3),repeat=2):G["B"][10*k+j]=sub(V[j],K[k])
    return G

def minsum(*L):return {add(*row) for row in product(*L)}
def minimize(rows):
    ans={}
    for v in rows:
        L=v[:-1];b=v[-1]
        if not any(L):
            if b>0:return None
            continue
        g=reduce(gcd,L)
        assert b>=0
        # All positive RHS encode strictness; with conic scaling only the sign matters.
        vv=tuple(a//g for a in L)
        ans[vv]=max(ans.get(vv,0),int(b>0))
    return [k+(b,) for k,b in ans.items()]
def solve(rows):
    X=minimize(rows);trace=[]
    if X is None:return False,trace
    while X:
        n=len(X[0])-1
        counts=[(sum(v[j]>0 for v in X),sum(v[j]<0 for v in X)) for j in range(n)]
        j=min(range(n),key=lambda j:counts[j][0]*counts[j][1]+len(X)-sum(counts[j]))
        pos=[];neg=[];nil=[]
        for row in X:
            dot=row[j]
            s=row[:j]+row[j+1:]
            if not dot:nil.append(s)
            elif dot>0:pos.append((dot,s))
            else:neg.append((-dot,s))
        trace.append((j,len(X),len(pos),len(neg),len(nil)))
        X=minimize(nil+[add(scale(a,q),scale(b,p)) for (p,a),(q,b) in product(pos,neg)])
        if X is None:return False,trace
    return True,trace

def run():
    T=load();G=weights(); LG=[[{add(G[m][x],scale(t,p)) for x,p,_ in f} for m,f in zip('ABC',z)] for z in T]
    E=defaultdict(int)
    for x in T:
        for (i,p,a),(j,q,b),(k,r,c) in product(*x):E[i,j,k,p+q+r]+=a*b*c
    residual={(i,j,k,p) for (i,j,k,p),a in E.items() if p>0 and a}
    err=[add(G["A"][i],G["B"][j],G["C"][k],scale(t,p))+(1,) for i,j,k,p in residual]
    tape=[t+(1,)]+err
    out=[]
    for i,j in permutations(range(len(T)),2):
        WB={add(G["A"][u],G["A"][v],scale(t,p)) for u,v,p in wedge(T[i][0],T[j][0])}
        WA={add(G["B"][u],G["B"][v],scale(t,p)) for u,v,p in wedge(T[i][1],T[j][1])}
        if not WB:raise AssertionError("This tape unexpectedly has an identical long ray")
        bi,ai,gi=LG[i]
        bj,aj,gj=LG[j]
        thi=minsum(WB,ai,gi)
        thii=minsum(WA,WB,ai,bi,gi,gi)
        cards=[]
        for OB,OA in product(sorted(bj),sorted(aj)):
            R=tape+[sub(f,OB)+(0,) for f in bj]+[sub(f,OA)+(0,) for f in aj]
            R += [sub(f,OB)+(1,) for f in thi]
            R += [sub(f,add(OB,OA))+(1,) for f in thii]
            yes,tr=solve(R);cards.append(dict(feasible=yes,steps=tr))
        out.append(dict(first=i+1,second=j+1,feasible=any(c['feasible'] for c in cards),cases=cards))
    print("ordered pair directions",len(out),"active charts",sum(len(q['cases']) for q in out),"feasible",[(x['first'],x['second']) for x in out if x['feasible']],flush=True)
    Path('C-FMM-1227-WIDTH8-OPEN-MIRROR-DIAGONAL-LP-EXACT.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
