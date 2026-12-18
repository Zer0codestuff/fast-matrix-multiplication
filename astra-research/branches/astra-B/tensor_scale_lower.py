"""Topology-free 2-primary scale lower bound for the public fixed rank-48 tensor."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import math,json,sys
from slp_tools import parse,calc,tensor_ok

LO=0x55555555
@lru_cache(maxsize=16384)
def group_set(es):return frozenset(es)
def add(x,y):return (x^y)^(((x&y)&LO)<<1)
def twice(x):return (x&LO)<<1
def enc(row):return sum((int(x)%4)<<(2*i) for i,x in enumerate(row))
@lru_cache(maxsize=120000)
def extend(g,v):
 if v in group_set(g):return g
 q=set(g);x=v
 while x not in g:
    q.update(add(x,y) for y in g);x=add(x,v)
 return tuple(sorted(q))
@lru_cache(maxsize=120000)
def kappa(g):
 k=sum(not(v&LO) for v in g);assert k>0 and k&(k-1)==0;return k.bit_length()-1

def primitive(row):
 den=math.lcm(*(x.denominator for x in row));R=[int(x*den) for x in row];c=math.gcd(*R);assert c
 return [x//c for x in R],F(c,den)

def data():
 A=parse('sources/201_L.slp',16,48);B=parse('sources/201_R.slp',16,48);P=parse('sources/201_P.slp',48,16)
 C=parse('201-Pt.slp',16,48);aa,bb,pp,cc=[calc(X)[1] for X in (A,B,P,C)]
 assert cc==list(zip(*pp)) and tensor_ok(aa,bb,pp)==[0,0,0]
 slices=list(zip(*([primitive(row) for row in W] for W in (aa,bb,cc))))
 demands=[];weights=[]
 for i,V in enumerate(slices):
    p=math.prod(x[1] for x in V);weights.append(str(p));assert p in (1,F(1,4))
    if p==F(1,4):demands.append((i,[enc(x[0]) for x in V]))
 return demands,weights

def lower(demands,cap):
 E=[tuple(z) for i,z in demands];rank_times=[];seen=set();choices=[]
 def level(g,v):return 2 if v in g else 1 if twice(v) in g else 0
 def search(H,R,allow):
    s=(H,R,allow)
    if s in seen:return False
    seen.add(s);K=sum(kappa(g) for g in H)
    if K>allow:return False
    G=tuple(group_set(x) for x in H);missing=[]
    for i,v in enumerate(E):
        if R>>i&1:continue
        l=tuple(level(g,x) for g,x in zip(G,v));d=sum(l)
        if d<2:missing.append((i,v,l))
    if not missing:return True
    if len(missing)<=allow-K:
        choices.append(('weights',[demands[i][0] for i,v,l in missing]));return True
    subset=missing[:]
    best=None
    for i,v,l in subset:
        dd=sum(l);C=[]
        if K<allow:C.append((H,R|1<<i,allow-1,('weight',demands[i][0])))
        def jump(assign):
            gg=tuple(extend(g,v[t] if a==2 else twice(v[t])) if a else g for t,(g,a) in enumerate(zip(H,assign)))
            if sum(kappa(g) for g in gg)<=allow:C.append((gg,R,allow,('allocate',demands[i][0],list(assign))))
        for t in range(3):
            if l[t]<2:
                x=[0]*3;x[t]=2 if dd==0 else (2 if l[t]==1 else 1);jump(x)
        if dd==0:
            for i0,j0 in [(0,1),(0,2),(1,2)]:
                x=[0]*3;x[i0]=x[j0]=1;jump(x)
        if best is None or len(C)<len(best):best=C
        if not best:return False
    for hh,rr,cc,move in best:
        choices.append(move)
        if search(hh,rr,cc):return True
        choices.pop()
    return False
 ans=search(((0,),(0,),(0,)),0,cap)
 return dict(cap=cap,satisfiable=ans,states=len(seen),witness=choices if ans else [])

if __name__=='__main__':
 E,W=data();res=[]
 for q in range(5):
    result=lower(E,q);res.append(result);print(result,flush=True)
    if result['satisfiable']:break
 Path('TENSOR-SCALE-LOWER-201.json').write_text(json.dumps(dict(demands=E,weights=W,results=res,scope='same 48 projective rank-one tensor terms; arbitrary rational gauges and linear topologies'),indent=2)+'\n')
