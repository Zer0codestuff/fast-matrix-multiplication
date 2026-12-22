#!/usr/bin/env python3
"""Solve the discovered physical lookahead policy at lambda=3+sqrt(11)."""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import json
p=Path(__file__).parent
rows={}
for line in (p/'F640_ADAPTIVE_GHOST_EXTENDED_OPT_POLICY.tsv').read_text().splitlines():
    s,m,t,k,*ids=map(int,line.split())
    assert k==len(ids)
    rows[s]=(m,t,tuple(ids))
adj={s:x[2] for s,x in rows.items()}
revs={s:[] for s in rows}
for s,a in adj.items():
    for t in a:revs[t].append(s)
seen=set();order=[]
def dfs(s):
    if s in seen:return
    seen.add(s)
    for t in adj[s]:dfs(t)
    order.append(s)
for s in rows:dfs(s)
seen=set();scc=[]
def back(s,C):
    if s in seen:return
    seen.add(s);C.append(s)
    for t in revs[s]:back(t,C)
for s in reversed(order):
    c=[];back(s,c)
    if c:scc.append(c)
def num(a=0,b=0):return(Q(a),Q(b))
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def mul(x,y):return(x[0]*y[0]+11*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(x):
    t=x[0]**2-11*x[1]**2
    assert t
    return(x[0]/t,-x[1]/t)
def pos(x):
    a,b=x
    if a>=0 and b>=0:return a>0 or b>0
    if a<=0 and b<=0:return False
    return a*a>11*b*b if a>0 else 11*b*b>a*a
lam=num(3,1)
weight={4095:num(1),3767:mul(num(2),inv(lam))}
for C in reversed(scc):
    if set(C)=={4095,3767}:
        for i in C:
            r=num()
            for j in adj[i]:r=add(r,weight[j])
            assert r==mul(lam,weight[i])
        continue
    ids={s:i for i,s in enumerate(C)};n=len(C)
    A=[[lam if i==j else num() for j in range(n)]+[num()] for i in range(n)]
    for i,c in enumerate(C):
        for j in adj[c]:
            if j in ids:A[i][ids[j]]=sub(A[i][ids[j]],num(1))
            else:A[i][-1]=add(A[i][-1],weight[j])
    for i in range(n):
        k=next(j for j in range(i,n) if A[j][i]!=num())
        A[i],A[k]=A[k],A[i]
        t=inv(A[i][i]);A[i]=[mul(x,t) for x in A[i]]
        for k in range(n):
            if k==i:continue
            t=A[k][i]
            A[k]=[sub(x,mul(t,y)) for x,y in zip(A[k],A[i])]
    for i,s in enumerate(C):
        assert pos(A[i][-1])
        weight[s]=A[i][-1]
for s in rows:
    y=num()
    for t in adj[s]:y=add(y,weight[t])
    assert y==mul(lam,weight[s])
D=lcm(*(x.denominator for w in weight.values() for x in w))
out=[(s,*[int(t*D) for t in w]) for s,w in sorted(weight.items())]
(p/'F641_LOOKAHEAD_GHOST_EXTENDED_PRICE_INTEGER.tsv').write_text(str(D)+'\n'+'\n'.join(' '.join(map(str,row)) for row in out)+'\n')
print(json.dumps({'states':len(weight),'scc_counts_by_size':{k:sum(len(c)==k for c in scc) for k in set(map(len,scc))},
                  'integer_scale':D,'largest_numerator':max(abs(i) for _,a,b in out for i in (a,b)),
                  'core_policy':{s:rows[s] for s in (4095,3767)}},indent=2))
