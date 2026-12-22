#!/usr/bin/env python3
"""Exact finite subfield blocks + fixed linear batching, q=4 Q=16 w=3."""
from itertools import product
from collections import defaultdict, Counter
from pathlib import Path
from random import Random
import json

Q=16
K=range(Q)
def km(a,b):
    s=0
    while b:
        if b&1:s^=a
        a<<=1
        if a&Q:a^=0b10011
        b>>=1
    return s
F=tuple(a for a in K if km(km(a,a),km(a,a))==a)
q=len(F)
rep=lambda a:min(a^b for b in F)
cosets=tuple(sorted(set(map(rep,K))))
assert len(F)==4
assert all(a^b in F and km(a,b) in F for a,b in product(F,repeat=2))
w=3;dlocal=q*q*w
local=[(a,x,b) for a,x,b in product(F,repeat=3)]
physlocal=lambda g:((g[0],g[2]),(g[1],g[2]^km(g[0],g[1])))
indA={t:i for i,t in enumerate((a,b,l) for a,b,l in product(F,F,range(w)))}
indB={t:i for i,t in enumerate((x,y,l) for x,y,l in product(F,F,range(w)))}
match={}
# width-three RR tape geometry is verified separately; for replay use full
# local additive slope cosets with fixed relative s=r=1, polar in F4.
vb=F[1:3]
pol=lambda a:km(*vb) if a==vb[0]^vb[1] else 0
for g in local:
    a,x,b=g;t=a^x;beta=b^km(t,a)^pol(a)
    M=tuple((u,t^u,beta^km(t,u)^pol(u)) for u in F)
    assert g in M
    match[g]=M
assert len(set(match.values()))*q==len(local)
maps=(lambda j,l:(j&1)^((j>>1)&1) if l==1 else j&1)
def inputs(M,j,l):
    (a,b),(x,y)=physlocal(M[j])
    return indA[a,b,l],indB[x,y,l]
def expand(L,R,sign=1,prodcoef=None):
    if prodcoef is None:prodcoef=defaultdict(int)
    for (a,x),(b,y) in product(L,R):prodcoef[a,b]+=sign*x*y
    return prodcoef
private=[];shared=[];bank=[];bankloc={};dec=[];gatesA=[];gatesB=[]
def include(L,R):
    assert len({a for a,x in L})==len(L) and len({b for b,x in R})==len(R)
    for v in (L,R):assert all(s in (-1,1) for a,s in v)
    ga=len(gatesA);gatesA.append(L);gatesB.append(R)
    return ga
shared_keys={}
for M in sorted(set(match.values())):
    for l,z in product(range(w-1),range(2)):
        ii=[inputs(M,j,l) for j in range(q) if maps(j,l)==z]
        shared_keys[M,l,z]=include([(a,1) for a,b in ii],[(b,1) for a,b in ii])
        shared.append(shared_keys[M,l,z])
for g in local:
    M=match[g];i=M.index(g)
    a,b=inputs(M,i,w-1)
    L=[(a,1)];R=[(b,-1)]
    for j in range(q):
        if j==i:continue
        Ls=[l for l in range(w-1) if maps(j,l)==maps(i,l)]
        assert len(Ls)<=1
        if Ls:
            a,b=inputs(M,j,Ls[0]);L.append((a,1));R.append((b,1))
    v=include(L,R);private.append(v)
    used=[shared_keys[M,l,maps(i,l)] for l in range(w-1)]
    mon=expand(L,R,-1)
    for e in used:expand(gatesA[e],gatesB[e],1,mon)
    for l in range(w):
        a,b=inputs(M,i,l)
        mon[a,b]-=1
    corr=[(e,1) for e in used]
    for (a,b),c in mon.items():
        if not c:continue
        assert c in (-1,1)
        if (a,b) not in bankloc:
            bankloc[a,b]=include([(a,1)],[(b,1)])
            bank.append(bankloc[a,b])
        corr.append((bankloc[a,b],-c))
    dec.append((v,corr))
assert len(private)==len(local) and len(private)+len(shared)+len(bank)==len(gatesA)

rand=Random(51941591)
M=7
A={t:tuple(rand.randrange(M) for i in range(4)) for t in product(K,K,range(w))}
B={t:tuple(rand.randrange(M) for i in range(4)) for t in product(K,K,range(w))}
ma=lambda a,b:tuple((x+y)%M for x,y in zip(a,b))
sc=lambda s,a:tuple(s*x%M for x in a)
def mm(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%M for i,j in product(range(2),repeat=2))
def msum(a):
    s=(0,)*4
    for v in a:s=ma(s,v)
    return s
assert any(mm(A[i],B[i])!=mm(B[i],A[i]) for i in A)
tiles=tuple(product(cosets,repeat=3));I=len(tiles)
L=[[None]*I for j in range(dlocal)];R=[[None]*I for j in range(dlocal)]
lcopy=Counter();rcopy=Counter()
expected=set()
for k,(a0,x0,b0) in enumerate(tiles):
    for (a,b,l),i in indA.items():
        z=(a0^a,b0^b^km(x0,a),l); L[i][k]=A[z];lcopy[z]+=1
    for (x,y,l),i in indB.items():
        z=(x0^x,b0^y^km(a0,x)^km(a0,x0),l);R[i][k]=B[z];rcopy[z]+=1
    for a,x,b in local:
        A0,X0,B0=(a0^a,x0^x,b0^b^km(x0,a))
        Y0=b0^km(a,x)^b^km(a0,x)^km(a0,x0)
        assert Y0==km(A0,X0)^B0
        assert (A0,X0,B0) not in expected
        expected.add((A0,X0,B0))
assert set(lcopy)==set(rcopy)==set(A) and set(lcopy.values())==set(rcopy.values())=={Q//q}
assert len(expected)==Q**3

def apply_same(T,X): # evaluate fixed coefficient matrix on all batch columns
    return [[msum(sc(s,X[j][b]) for j,s in row) for b in range(len(X[0]))] for row in T]
ga=apply_same(gatesA,L);gb=apply_same(gatesB,R)
P=[[mm(a,b) for a,b in zip(U,V)] for U,V in zip(ga,gb)]  # paid products, no cross-batch
bank_set=set(bank)
cor=apply_same([[(j,s) for j,s in C if j in bank_set] for p,C in dec],P)
# Shared values are a different fixed matrix batched by matching, not tile.
# Drop shared gates completely from every bank decoder and compare both phases independently.
match_list=sorted(set(match.values()))
local_index={g:j for j,g in enumerate(local)}
shared_index={(l,z):i for i,(l,z) in enumerate(product(range(w-1),range(2)))}
shared_batch=[[P[shared_keys[M,l,z]][tile] for tile,M in product(range(I),match_list)]
              for l,z in shared_index]
shared_D=[[(shared_index[l,maps(j,l)],1) for l in range(w-1)] for j in range(q)]
shared_res=apply_same(shared_D,shared_batch)
for j in range(q):
    for col,(tile,packet) in enumerate(product(range(I),match_list)):
        zi=local_index[packet[j]]
        assert shared_res[j][col]==msum(sc(s,P[jj][tile]) for jj,s in dec[zi][1]
                                       if jj not in bank_set)
        cor[zi][tile]=ma(cor[zi][tile],shared_res[j][col])
got=0
for k,(a0,x0,b0) in enumerate(tiles):
    for z,((a,x,b),(p,C)) in enumerate(zip(local,dec)):
        ap,xp,bp=(a0^a,x0^x,b0^b^km(x0,a))
        yp=km(ap,xp)^bp
        expect=msum(mm(A[ap,bp,l],B[xp,yp,l]) for l in range(w))
        assert ma(cor[z][k],sc(-1,P[p][k]))==expect
        got+=1
out={"label_large":"GF(16)","label_small":"GF(4)","data":"M2(F7)","lanes":w,
     "tiles":I,"physical_endpoint_copies_per_side_lane":Q//q,
     "local_template":{"input_coords":dlocal,"outputs":len(local),
                       "private":len(private),"shared":len(shared),"literal_bank":len(bank)},
     "shared_independent_batch_columns":len(match_list)*I,
     "verified_ordered_outputs":got}
Path(__file__).with_name("RR-SUBFIELD-BATCHED-POLYWIDTH-SEPARATE-SHARED-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
