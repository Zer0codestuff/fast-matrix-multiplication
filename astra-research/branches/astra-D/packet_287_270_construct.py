"""Explicit six-term path through U287 and W270, then merge the two pole-2 residues."""
from fractions import Fraction as Q
from verify_tensor import read
from invariant_gauge import val3,norm
from pathlib import Path
from collections import defaultdict
import math,json
F=Path('../astra-A/FMM-A36-target-first-scheme.json');d,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
def lin(*w):
    out={}
    for s,t in w:
        for i,k in t:
            w0=out.get(i,0)+s*k
            if w0:out[i]=w0
            else:out.pop(i,None)
    return list(sorted(out.items()))
def R(a,b,s=1,t=1):return lin((s,a),(t,b))
def z(i):w,f=T[i];M=[list(x) for x in f];return w,M
case=[65,117,147,306,287,270,71]
w0,(A0,B0,C0)=z(65);w1,(AA,B1,C1)=z(117);w2,(A1,B2,CC)=z(147);w3,(A2,BB,C2)=z(306)
w4,(p,Bp,Cp)=z(287);w5,(A5,B5,C5)=z(270);w6,(A6,B6,C6)=z(71)
assert AA==A0 and CC==C1 and BB==B2
assert [w0,w1,w2,w3,w4,w5,w6]==[Q(1,9)]+[Q(1,3)]*5+[Q(1,9)]
assert p==lin((-1,A0),(-1,A1),(1,A2))
assert C5==lin((-2,C1),(-1,C2),(1,Cp))
assert C6==lin((-1,C0),(-3,C5))
am=R(A6,A0,Q(1,3),Q(-1,3));bm=R(B6,B0,Q(1,3),Q(-1,3))
assert all(x.denominator==1 for f in (am,bm) for _,x in f)
am=[(i,int(x)) for i,x in am];bm=[(i,int(x)) for i,x in bm]
new4=[
    (w0,[A0,B0,C0]),
    (w1,[A0,R(B1,B2,1,-1),C1]),
    (w1,[A2,B2,R(C1,C2)]),
    (-w1,[p,B2,C1])
]
vnew=[
    new4[0],new4[1],
    (w1,[R(A2,p),B2,R(C1,C2)]),
    (w1,[p,R(Bp,B2,1,-1),R(C1,C2,2,1)]),
    (w1,[p,Bp,C5]),
    (w1,[A5,B5,C5])
]
final=vnew[1:4]+[
    (-w1,[A0,bm,C0]),
    (-w1,[am,B6,C0]),
    vnew[4],vnew[5],
    (-w1,[A6,B6,C5])
]
def delta(ids,items):
    den=math.lcm(*(w.denominator for w,*_ in [T[i] for i in ids]+items))
    C=defaultdict(int)
    for k,H in ((1,items),(-1,[T[i] for i in ids])):
      for w,(U,V,W) in H:
        w=k*int(den*w)
        for i,u in U:
          for j,v in V:
            a=w*u*v
            for k0,b in W:C[i,j,k0]+=a*b
    assert not any(C.values())
    return len(C)
for i,ct in enumerate(((case[:4],new4),(case[:6],vnew),(case,final))):print('delta',i+1,delta(*ct),flush=True)
def product(F,G):
    return {(i,j):p*q for i,p in F for j,q in G}
def kernel(L):
    G={};R=[]
    for j,u in enumerate(L):
        v=dict(u);w={j:Q(1)}
        for p,(x,y) in G.items():
            a=v.get(p,0)
            if a:
                for i,b in x.items():
                    r=v.get(i,0)-a*b
                    if r:v[i]=r
                    else:v.pop(i,None)
                for i,b in y.items():w[i]=w.get(i,0)-a*b
        if not v:R.append(w);continue
        p=min(v);a=Q(v[p]);G[p]=({i:b/a for i,b in v.items()},{i:b/a for i,b in w.items() if b})
    return R
def score(rows):
    vv=[val3(norm(f,w)[0]) for w,f in rows]
    return [len(rows),sum(x<0 for x in vv),-sum(min(0,x) for x in vv),vv]
old=[T[i] for i in case];pokes=[]
for j in range(3):
    K=kernel([product(f[(j+1)%3],f[(j+2)%3]) for w,f in final])
    for q in K:
        for i,z0 in q.items():
            if not z0:continue
            updated=[]
            for a,(w,f) in enumerate(final):
                if a==i:continue
                q0=q.get(a,0)
                if q0:
                    f=list(f);f[j]=R(f[j],final[i][1][j],w,-q0*final[i][0]/z0);w=Q(1)
                    if not f[j]:continue
                    f[j]=[(i,Q(x)) for i,x in f[j]]
                updated.append((w,f))
            if all(x.denominator==1 for w,f in updated for u in f for _,x in u):
                v=score(updated)
            else:v=None
            pokes.append(dict(axis=j,pivot=i,relation={k:str(v) for k,v in q.items()},score=v))
r=dict(sha=h,ids=case,old=score(old),exposing_287=score(new4),exposing_270=score(vnew),eight=score(final),reducible=pokes)
print(r);Path('packet_287_270_construct_result.json').write_text(json.dumps(r,indent=2)+'\n')
