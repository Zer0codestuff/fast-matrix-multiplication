"""Seek cubic further savings by sharing local Steiner components across two cycles."""
from collections import defaultdict,deque,Counter
from itertools import product,combinations
from pathlib import Path
import json
from e12_cube_steiner import targets,canon

def metric(a,b):return min(sum(x!=s*y for x,y in zip(a,b)) for s in (-1,1))
A=list(product(range(1,5),[i for i in range(-8,9) if i],[i for i in range(-8,9) if i]))
r0=targets(0);r1=[(x,y+(4 if y>0 else -4),z+(4 if z>0 else -4)) for x,y,z in r0]
R=r0+r1;RD=set(R)
def terminal_mask(a):return sum(1<<j for j,t in enumerate(R) if metric(a,t)==1)
def mask(nodes):
 r=0
 for s in nodes:r|=M[s]
 return r
M=[terminal_mask(a) for a in A]
assert max(x.bit_count() for x in M)==2
B=[i for i,x in enumerate(M) if x.bit_count()==2];BM=set(B)
def cross(u):return bool(M[u]>>8 and M[u]&255)
print('target pairs full bridge states:',len(B),Counter(cross(u) for u in B),flush=True)

G={i:{j for j in B if j!=i and (metric(A[i],A[j])==1 or M[i]&M[j])} for i in B}
seen=set();comps=[]
for i in B:
 if i in seen:continue
 seen.add(i);todo=[i]
 for u in todo:
    for v in G[u]-seen:todo.append(v);seen.add(v)
 comps.append(todo)
print('component sizes',sorted(map(len,comps),reverse=True),flush=True)
 
good={};exact={}
print('bridge degree',Counter(map(len,G.values())),flush=True)
for L in comps:
 J={i:j for j,i in enumerate(L)};G0=[sum(1<<J[j] for j in G[i]) for i in L]
 cur={1<<i for i in range(len(L))}
 for h in range(1,7):
    print('level',h,len(cur),flush=True);nxt=set()
    for b in cur:
        p=0;z=0;s0=b;Q=[]
        while s0:
            s=s0&-s0;s0-=s;i=s.bit_length()-1;u=L[i]
            p|=M[u];z|=G0[i];Q.append(u)
        save=p.bit_count()-h-1
        if save>0 and (p not in good or save>good[p][0]):good[p]=(save,Q)
        if h<6:
            z&=~b
            while z:
                s=z&-z;z-=s;nxt.add(b|s)
    cur=nxt
print('positive connected components',len(good),Counter(x[0] for x in good.values()),flush=True)
D=[0]*65536;P=[None]*65536
for m in range(65536):
 for g,(s,L) in good.items():
    if g&m:continue
    j=g|m
    if D[j]<D[m]+s:D[j]=D[m]+s;P[j]=(m,g)
best=max(D);m=D.index(best);small=m;out=[]
while P[m]:
 m,p=P[m];s,L=good[p];out.append(dict(mask=p,savings=s,bridges=[A[i] for i in L],covered=[R[i] for i in range(16) if p>>i&1]))
data=dict(minop=32-best,savings=best,terminals=R,components=out,allowed_helpers=6,bridges_or_terminals=True)
print(data,flush=True)
Path('E12-TWO-CUBE-BRIDGES.json').write_text(json.dumps(data,indent=2)+'\n')
