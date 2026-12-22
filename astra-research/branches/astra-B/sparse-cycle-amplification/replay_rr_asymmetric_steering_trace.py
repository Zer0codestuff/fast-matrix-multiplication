#!/usr/bin/env python3
"""Independent finite trace gate-to-bank chart, GF9 labels, GF128 shadow, M2(F2) data."""
from itertools import product
from random import Random
from pathlib import Path
import json

# Shape-local label field GF(9), z^2=2.
K=tuple(range(9)); V=tuple(range(3)); X=V
la=lambda a,b:(a+b)%3+3*((a//3+b//3)%3)
ln=lambda a:la(a,a)
ls=lambda a,b:la(a,ln(b))
lm=lambda a,b:(a%3*(b%3)+2*(a//3)*(b//3))%3+3*((a//3*(b%3)+b//3*(a%3))%3)
pi=lambda a:a%3
sc=lambda x:x
T=tuple(a for a in K if pi(a)==0)
C=tuple(sorted({min(la(x,v) for v in X) for x in K}))
assert len(C)==3
rr=(1,2,2); ss=(4,5,8) # types 0 and 2 have equal products, opposite directions
assert all(pi(lm(rr[t],v))==pi(lm(ss[t],v)) for t,v in product(V,repeat=2))
assert any(lm(s,1) not in X for s in ss)

# Auxiliary trace field GF(128) with irreducible z^7+z+1.
q=128
def bm(a,b):
    s=0
    while b:
        if b&1:s^=a
        a<<=1
        if a&q:a^=0b10000011
        b>>=1
    return s
B=[[bm(a,b) for b in range(q)] for a in range(q)]
assert all(0 not in B[a][1:] for a in range(1,q))
def pw(a,b):
    z=1
    while b:
        if b&1:z=B[z][a]
        a=B[a][a];b>>=1
    return z
def orbit(e):
    R={e}; v=2*e%(q-1)
    while v not in R:R.add(v);v=2*v%(q-1)
    return R
ee=(0,5,47); orbs=list(map(orbit,ee))
assert sum(map(len,orbs))==len(set().union(*orbs))
D={0}
for e,f in product(set().union(*orbs),repeat=2):
    k=(e-f)%(q-1);v=k
    while v:D.add(v);v=(v-1)&k
D=sorted(D); ndim=len(D)
zeta=next(a for a in range(2,q) if len({pw(a,i) for i in range(q-1)})==q-1)
helpers=[pw(zeta,i) for i in range(ndim)]
target=(0,*[a for a in range(1,q) if a not in helpers][:2])
assert len(set(target)&set(helpers))==0
labels=helpers+list(target)
Vmat=[[pw(t,e) for e in D] for t in helpers]
aug=[row+[int(i==j) for j in range(ndim)] for i,row in enumerate(Vmat)]
for j in range(ndim):
    k=next(i for i in range(j,ndim) if aug[i][j])
    aug[j],aug[k]=aug[k],aug[j]
    scale=pw(aug[j][j],q-2)
    aug[j]=[B[scale][a] for a in aug[j]]
    for i in range(ndim):
        if i!=j and aug[i][j]:
            mult=B[aug[i][j]]
            aug[i]=[a^mult[b] for a,b in zip(aug[i],aug[j])]
inv=[r[ndim:] for r in aug]
def xsum(a):
    s=0
    for v in a:s^=v
    return s
def tr(a):
    return xsum(pw(a,2**j) for j in range(7))
W=[[tr(xsum(B[pw(t,e)][inv[i][j]] for i,e in enumerate(D)))
    for j in range(ndim)] for t in target]
assert all(a in (0,1) for row in W for a in row)
aa=lambda u,l:tr(pw(u,ee[l])) if u else 0
bb=lambda u,l:tr(pw(u,(-ee[l])%(q-1))) if u else 0
for i,j,l,ll in product(range(3),range(3),range(3),range(3)):
    if i!=j:continue
    for t in range(3):
        direct=aa(target[t]^target[i],l)*bb(target[t]^target[i],ll)
        fit=xsum(c*aa(h^target[i],l)*bb(h^target[i],ll) for h,c in zip(helpers,W[t]))
        assert direct^fit==int(i==t and l==ll)
# Data M2(F2), packed low bit first.
MM=lambda a,b:sum((sum(((a>>(2*i+k))&1)*((b>>(2*k+j))&1) for k in range(2))%2)<<(2*i+j) for i,j in product(range(2),repeat=2))
rnd=Random(6320195)
la_data={z:rnd.randrange(16) for z in product(K,K,range(3))}
lb_data={z:rnd.randrange(16) for z in product(K,K,range(3))}
assert any(MM(la_data[z],lb_data[z])!=MM(lb_data[z],la_data[z]) for z in la_data)
Afac={(a,b,u):xsum(la_data[a,b,l] for l in V if aa(u,l)) for a,b,u in product(K,K,range(q))}
Bfac={(x,y,u):xsum(lb_data[x,y,l] for l in V if bb(u,l)) for x,y,u in product(K,K,range(q))}
Bank={}
outputs=0;uses=0;pairs=0;prodgates=0;negative=0
for x0,t,H,bcp in product(C,V,T,K):
    xc=0 # X=r_t V in this finite case
    s,r=ss[t],rr[t];U=lm(s,r)
    sch=sc((pi(xc)-t)%3)
    def h(v):return lm(v,v)
    off={u:la(ln(lm(lm(s,xc),u)),lm(U,h(u))) for u in V}
    def actual(u):
        a=la(x0,la(la(sch,H),lm(s,u)))
        x=la(x0,la(xc,lm(r,u)))
        b=ls(la(bcp,off[u]),lm(a,x0))
        return a,x,b,la(lm(a,x),b)
    pts={u:actual(u) for u in V}
    corrected={}
    for gate in labels:
        a_in=xsum(Afac[pts[u][0],pts[u][2],gate^target[u]] for u in V)
        b_in=xsum(Bfac[pts[u][1],pts[u][3],gate^target[u]] for u in V)
        whole=MM(a_in,b_in); prodgates+=1
        corr=0
        for u,v in product(V,repeat=2):
            if u==v:continue
            R=gate^target[u]; deli=target[u]^target[v]
            if R==0 or R^deli==0:continue
            x_v=la(xc,lm(r,v))
            e=lm(U,la(la(lm(ls(v,u),v),h(v)),ln(h(u))))
            tau=(t+pi(lm(r,ls(v,u))))%3
            jnew=sc((pi(x_v)-tau)%3)
            dh=la(la(lm(s,u),sch),ln(jnew))
            assert dh in T
            Hbank=la(H,dh)
            bbankp=la(bcp,off[u])
            ka=la(x0,la(jnew,Hbank))
            kb=ls(bbankp,lm(ka,x0))
            kx=la(x0,x_v);ky=la(la(lm(ka,kx),kb),e)
            assert (ka,kb,kx,ky)==(pts[u][0],pts[u][2],pts[v][1],pts[v][3])
            key=(x0,tau,e,x_v,Hbank,bbankp,R,deli)
            value=MM(Afac[ka,kb,R],Bfac[kx,ky,R^deli])
            if key in Bank:assert Bank[key]==value
            else:Bank[key]=value
            corr^=Bank[key];uses+=1
            if lm(x0,lm(s,u)):negative+=1
        matched=xsum(MM(Afac[a,b,gate^target[u]],Bfac[x,y,gate^target[u]])
                     for u,(a,x,b,y) in pts.items())
        corrected[gate]=whole^corr
        assert corrected[gate]==matched
        pairs+=1
    for u,(a,x,b,y) in pts.items():
        dec=corrected[target[u]]^xsum(c*corrected[h] for c,h in zip(W[u],helpers))
        want=xsum(MM(la_data[a,b,l],lb_data[x,y,l]) for l in V)
        assert dec==want
        outputs+=1
assert outputs==729 and prodgates==pairs and negative>0 and len(Bank)<uses
result=dict(label_order=9,aux_order=q,data='M2(F2)',lanes=3,helpers=ndim,
            batch_columns=len(C),paid_eval_gates=prodgates,verified_gate_corrections=pairs,
            verified_bank_uses=uses,distinct_bank_values=len(Bank),
            wrong_locations_without_chirp=negative,verified_ordered_outputs=outputs)
Path(__file__).with_name('RR-ASYMMETRIC-STEERING-TRACE-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

