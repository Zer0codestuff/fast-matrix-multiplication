"""Smith screening of distinct 313 rank returns after crossing two initial packets."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as Q
import sys,math,json
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
from packet_smith_barrier import elementary
D=Path(__file__).resolve().parent
A=D.parent/'astra-A'
f=A/'FMM-A36-target-first-scheme.json';source,base,_,_,h=read(f)
T0=[norm(v,w) for w,*v in base]
IDS=[65,117,147,306,287,270,71]
Q0=json.load(open(D/'packet_8_exact_return_alternatives.json'))
N=[source[0]*source[1],source[1]*source[2],source[2]*source[0]]
def sign(f):
    g=1 if f[0][1]>0 else -1
    return tuple((i,g*v) for i,v in f),g
def prep(t):
    w,v=t;V=[]
    for f in v:
        z,k=sign(f);V.append(z);w*=k
    return w,tuple(V)
def seek(T,k,ids):
    a,b=(k+1)%3,(k+2)%3
    h0=[val3(T[j][0]) for j in ids]
    v0=sum(n<0 for n in h0);d0=-sum(min(0,n) for n in h0)
    if not d0:return None
    e=max(map(lambda n:-n,h0))
    M=np.zeros((N[a],N[b]),np.int64);mod=3**e
    for j in ids:
        w,f=T[j]
        if val3(w)>=0:continue
        z=int(w*mod)
        for x,v in f[a]:
            for y,q in f[b]:
                M[x,y]=(int(M[x,y])+z*v*q)%mod
    i=0;d1=0
    for j in range(e):
        i0=elementary(M,3**(e-j),3)
        i+=i0;d1+=i0*(e-j)
        M=M[i0:]//3
    if i<v0 or d1<d0:return dict(mode=k,ids=ids,old=[v0,d0],new=[i,d1])
    return None
seeds=[];best=(36,45)
for z0,g in enumerate(Q0):
    T=T0[:]
    for j,a in zip(IDS,g['terms'],strict=True):
        T[j]=(Q(a['weight']), [[(i,int(b)) for i,b in v] for v in a['vectors']])
    T=[prep(t) for t in T]
    rs=[]
    for k in range(3):
        F=defaultdict(list)
        for j,(w,v) in enumerate(T):F[v[k]].append(j)
        for ids in F.values():
            if len(ids)>1 and set(ids)&set(IDS):
                r=seek(T,k,ids)
                if r:rs.append(r)
    old=(sum(val3(w)<0 for w,v in T),-sum(min(0,val3(w)) for w,v in T))
    if rs:print(z0,old,rs,flush=True)
    seeds.append(dict(candidate=z0,old=old,smith=rs,more_shared=sum(1 for r in rs)))
(D/'packet_8_return_smith_result.json').write_text(json.dumps(dict(source=h,candidates=seeds),indent=2)+'\n')
print('TOTAL',len(seeds),'Smith opportunities',sum(bool(s['smith']) for s in seeds),flush=True)
