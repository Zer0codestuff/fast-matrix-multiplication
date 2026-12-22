#!/usr/bin/env python3
from itertools import product, permutations
from collections import Counter
import json
from functools import lru_cache
from pathlib import Path
rt=Path(__file__).parent
n=4
S={1}
@lru_cache(None)
def join(a,b):
    v=0
    for i in range(16):
        if (a>>i)&1:
            for j in range(16):
                if (b>>j)&1:v|=1<<(i^j)
    return v
for d in range(4):
    S|={join(a,1|(1<<i)) for a in list(S) for i in range(1,16)}
def perm(u,A):
    r=u&1
    for i in range(3):
        if (u>>(i+1))&1:r^=A[i]<<1
    return r
GL=[]
for A in permutations(range(1,8),3):
    if (A[0]^A[1]^A[2])!=0:GL.append(A)
assert len(GL)==168 and len(S)==67
todo=set(S); reps=[]; look={}
while todo:
    m=min(todo)
    orbit=set()
    for A in GL:orbit.add(sum(1<<perm(i,A) for i in range(16) if (m>>i)&1))
    idx=len(reps);reps.append(m)
    for v in orbit:
        todo.remove(v);look[v]=idx
names=[]
for v in reps:
    if (v&2):names.append("L")
    elif v==1:names.append("0")
    else:names.append("h"+str(v))
print("orbit vars",[(names[j],v.bit_count(),[x for x in range(16) if (v>>x)&1]) for j,v in enumerate(reps)])
short=lambda v:names[look[v]]
obj=short(1|(1<<3))
def split(rows):
    result=Counter()
    for c,v in rows:result[short(v)]+=c
    return tuple(sorted((k,v) for k,v in result.items() if v and k!="0"))
pairs={}
for a in S:
 for b in S:
    v=split(((1,a),(1,b),(-1,a&b),(-1,join(a,b))))
    if v:pairs.setdefault(v,[a,b])
print("shannon total",len(pairs))
def add(X,Y):
    v=Counter(dict(X))
    for k,j in Y:v[k]+=j
    return tuple(sorted((k,j) for k,j in v.items() if j))
def sc(c,X):return tuple((k,c*j) for k,j in X if c*j)
def sub(X,Y):return add(X,sc(-1,Y))
@lru_cache(None)
def I(A,B,C=1):
 return split(((1,join(A,C)),(1,join(B,C)),(-1,C),(-1,join(join(A,B),C))))
ZY={}
for A,B,C,D in product(sorted(v for v in S if v.bit_count()==2),repeat=4):
    f=add(add(I(A,B),I(A,join(C,D))),add(sc(3,I(C,D,A)),I(C,D,B)))
    f=sub(f,sc(2,I(C,D)))
    if f and f not in pairs:ZY.setdefault(f,[A,B,C,D])
print("non-Shannon ZY candidates",len(ZY))
def pretty(v):return (" ".join(f"{coef:+d}{n}" for n,coef in v))
for v in pairs:
    print(pretty(v),pairs[v])
out=dict(names=names,space_reps=reps,objective=obj,shannon=[(v,a) for v,a in pairs.items()],ZY=[(v,a) for v,a in ZY.items()])
(rt/"FANO-PROJECTED-ENTROPY-ORBIT-INEQUALITIES.json").write_text(json.dumps(out,indent=2)+"\n")
