#!/usr/bin/env python3
"""Independent finite exact coefficient/routing fixture; no RR setup assumed.
Labels GF(9), data M2(F7), every edge, with several distinct displacement pairs.
"""
from itertools import product
from collections import defaultdict
import json
from pathlib import Path
from random import Random

Q, P, zeta = 9, 7, 2             # GF(9): z^2=-1, data cube root 2
K = range(Q)
digit = lambda a,i: a//3**i%3
ks = lambda a,b: sum(((digit(a,i)+digit(b,i))%3)*3**i for i in range(2))
kn = lambda a: sum(((-digit(a,i))%3)*3**i for i in range(2))
kd = lambda a,b: ks(a, kn(b))
def km(a,b):
    x,y=map(lambda i:digit(a,i),range(2))
    t,u=map(lambda i:digit(b,i),range(2))
    return (x*t-y*u)%3+3*((x*u+y*t)%3)
proj=lambda x: digit(x,0)
T=lambda a,x:(proj(x)-proj(a))%3
dot=lambda x,y:sum(digit(x,i)*digit(y,i) for i in range(2))%3
inv=lambda a:next(b for b in K if km(a,b)==1)
zero=(0,)*4
rng=Random(519674)
ma=lambda a,b:tuple((x+y)%P for x,y in zip(a,b))
sc=lambda s,a:tuple(s*x%P for x in a)
def mm(a,b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%P
                 for i in range(2) for j in range(2))
def msum(a):
    s=zero
    for v in a:s=ma(s,v)
    return s
def dft(seq,chars,ev,sign=1,scale=1):
    return {f:sc(scale, msum(sc(pow(zeta,(sign*ev(f,v))%3,P),x)
                   for v,x in seq.items())) for f in chars}

edges=list(product(K, repeat=3))  # (a,x,b)
pair=lambda q:((q[0],q[2]),(q[1],ks(km(q[0],q[1]),q[2])))
A={i:[tuple(rng.randrange(P) for z in range(4)) for l in range(2)]
   for i in product(K,repeat=2)}
B={i:[tuple(rng.randrange(P) for z in range(4)) for l in range(2)]
   for i in A}
assert any(mm(A[i][0],B[i][0])!=mm(B[i][0],A[i][0]) for i in A)
steer={0:(3,6),1:(1,4),2:(5,8)}
assert all(kd(r,s)%3==0 and s*r for s,r in steer.values())
V=range(3)
def move(q,v):
    a,x,b=q
    s,r=steer[T(a,x)]
    return (ks(a,km(s,v)),ks(x,km(r,v)),
            kd(kd(b,km(km(s,x),v)),km(2,km(km(s,r),km(v,v)))))
def TL(A,X,B,q):
    a,b=q
    return (ks(a,A),ks(kd(b,km(X,a)),B))
def TR(A,X,B,q):
    x,y=q
    return (ks(x,X),ks(ks(y,km(A,x)),ks(km(A,X),B)))
def act(A,X,B,q):
    a,x,b=q
    a1,b1=TL(A,X,B,(a,b))
    return (a1,ks(x,X),b1)
def invt(A,X,B):
    return (kn(A),kn(X),kn(ks(B,km(A,X))))
def representative(x,s):
    return min(ks(x,km(s,v)) for v in V)
matches={}
checks=defaultdict(int)
for q in edges:
    block=tuple(sorted(move(q,v) for v in V))
    for p in V:
        for v in V:
            assert move(move(q,p),v)==move(q,ks(p,v))
            checks["reanchor"]+=1
    matches[q]=block
blocks=sorted(set(matches.values()))
assert len(blocks)*len(V)==len(edges)

bkeys=[set(),set()]
routes=[{},{}]
for q in edges:
    i,j=pair(q)
    routes[0][q]=tuple((i,pair(g)[1]) for g in matches[q] if g!=q)
    routes[1][q]=tuple((pair(g)[0],j) for g in matches[q] if g!=q)
    for channel in range(2): bkeys[channel].update(routes[channel][q])
bank=[{(i,j):mm(ma(A[i][0],sc(-1,A[i][1])),B[j][0]) for i,j in bkeys[0]},
      {(i,j):mm(A[i][0],ma(B[j][0],B[j][1])) for i,j in bkeys[1]}]
corr=[]
for c in range(2):
    # At common zero physical vertex, orbit representative e=(first g digit,
    # intercept). Move inside the orbit along h=3j (left/right shear).
    H=range(3)
    anchor0=(0,0)
    anchors=A if c==0 else B
    orbit=sorted({(w%3,y) for row,col in bkeys[c]
                  for w,y in ((col if c==0 else row),)
                  if (row if c==0 else col)==anchor0})
    arrays={}
    for i in anchors:
        U=(i[0],i[0],i[1] if c==0 else kd(i[1],km(i[0],i[0])))
        Ui=invt(*U)
        assert (TL(*U,anchor0) if c==0 else TR(*U,anchor0))==i
        for e,y in orbit:
            box={}
            for h in H:
                k=(i,TR(*U,(e+3*h,y))) if c==0 else (TL(*U,(e+3*h,y)),i)
                box[h]=bank[c][k]
            arrays[i,e,y]=dft(box,H,lambda f,h:f*h)
        # Exact set equality: expansion into orbits does not silently omit
        # or add bank keys (even though an analytic superset would be fine).
        reconstructed={(i,TR(*U,(e+3*h,y))) if c==0 else (TL(*U,(e+3*h,y)),i)
                       for e,y in orbit for h in H}
        assert reconstructed=={key for key in bank[c] if key[c]==i}
        checks[f"bank_orbit{c}"]+=len(reconstructed)
    kernel={}
    for t in range(3):
        q=(0,t,0) if c==0 else ((-t)%3,0,0)
        S=defaultdict(int)
        for key in routes[c][q]:
            w,y=key[1-c]; S[w%3,y,w//3]+=1
        for e,y in orbit:
            for f in H:
                kernel[t,e,y,f]=sum(S[e,y,u]*pow(zeta,(-f*u)%3,P) for u in H)%P
        # Verify exact translated lists for every center, not just values.
        for i in anchors:
            U=(i[0],i[0],i[1] if c==0 else kd(i[1],km(i[0],i[0])))
            for h in H:
                shear=(0,3*h,0) if c==0 else (3*h,0,0)
                q1=act(*U,act(*shear,q))
                kb=[]
                for l,r in routes[c][q]:
                    kb.append((TL(*U,TL(*shear,l)),TR(*U,TR(*shear,r))))
                assert set(kb)==set(routes[c][q1])
                checks[f"equivariance{c}"]+=len(kb)
    recovered={}
    for i in anchors:
        U=(i[0],i[0],i[1] if c==0 else kd(i[1],km(i[0],i[0])))
        for t in range(3):
            yhat={f:msum(sc(kernel[t,e,y,f],arrays[i,e,y][f]) for e,y in orbit)
                  for f in H}
            y=dft(yhat,H,lambda h,f:h*f,sign=-1,scale=pow(3,-1,P))
            for h in H:
                q=(0,t+3*h,0) if c==0 else ((-t)%3+3*h,0,0)
                r=act(*U,q)
                assert r not in recovered
                assert y[h]==msum(bank[c][k] for k in routes[c][r])
                recovered[r]=y[h]
                checks[f"convolutions{c}"]+=1
    assert len(recovered)==Q**3
    corr.append(recovered)

def pregates(side):
    data=A if side==0 else B
    hats={a:dft({b:data[a,b][0] for b in K},K,dot) for a in K}
    expect={}
    for t,(s,r) in steer.items():
        sv,rv=(s,r) if side==0 else (r,s)
        for fixed in K:
            if representative(fixed,sv)!=fixed:continue
            choices=[z for z in K if (T(fixed,z) if side==0 else T(z,fixed))==t]
            outer={z:{} for z in choices}
            for f in K:
                chirp={}
                for v in V:
                    off=km(2,km(km(s,r),km(v,v)))
                    if side==0:off=kn(off)
                    chirp[v]=sc(pow(zeta,(-dot(f,off))%3,P),
                                hats[ks(fixed,km(sv,v))][f])
                hh=dft(chirp, V,lambda l,v:l*v)
                for z in choices:
                    sign=1 if side==0 else -1
                    outer[z][f]=hh[sign*dot(f,km(sv,z))%3]
            for z in choices:
                vals=dft(outer[z],K,dot,sign=-1,scale=pow(Q,-1,P))
                for b in K:
                    q=(fixed,z,b) if side==0 else (z,fixed,kd(b,km(z,fixed)))
                    block=matches[q]
                    assert block not in expect
                    assert vals[b]==msum(data[pair(h)[side]][0] for h in block)
                    expect[block]=vals[b]
                    checks[f"pregates{side}"]+=1
    assert len(expect)==len(blocks)
    return expect

asum,bsum=pregates(0),pregates(1)
shared={block:mm(asum[block],bsum[block]) for block in blocks}
for q in edges:
    i,j=pair(q); block=matches[q]
    ga=ma(ma(asum[block],sc(-1,A[i][0])),A[i][1])
    gb=ma(ma(bsum[block],sc(-1,B[j][0])),sc(-1,B[j][1]))
    lhs=msum([shared[block],sc(-1,mm(ga,gb)),sc(-1,corr[0][q]),sc(-1,corr[1][q])])
    rhs=ma(mm(A[i][0],B[j][0]),mm(A[i][1],B[j][1]))
    assert lhs==rhs
    checks["ordered_outputs"]+=1
out={"label":"GF(9)", "data":"M2(F7)", "steer":steer,
     "physical_outputs":len(edges),"matchings":len(blocks),"lane_count":2,
     "cost_finite_not_asymptotic":{"private":len(edges),"shared":len(blocks),
                                  "ordered_bank":[len(b) for b in bank]},
     "checks":dict(checks)}
Path(__file__).with_name("RR-WIDTH2-LINEAR-COMPILER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
