#!/usr/bin/env python3
"""Replay chart-kernel templates directly; C948's compiled convolution is separate."""
from itertools import product
from random import Random
from collections import Counter
import json
from pathlib import Path

def run(p,m,rel,ring):
    Q=p**m
    K=tuple(range(Q))
    powers=[p**i for i in range(m)]
    digits=[tuple(a//f%p for f in powers) for a in K]
    def pack(v):
        return sum(f*(x%p) for x,f in zip(v,powers))
    def add(a,b):
        return pack(x+y for x,y in zip(digits[a],digits[b]))
    def neg(a):
        return pack(-x for x in digits[a])
    def mul(a,b):
        z=[0]*(2*m-1)
        for i,j in product(range(m),repeat=2):
            z[i+j]+=digits[a][i]*digits[b][j]
        for j in range(2*m-2,m-1,-1):
            t=z[j]%p
            for i,c in enumerate(rel):
                z[i+j-m]+=t*c
        return pack(z[:m])
    A=[[add(a,b) for b in K] for a in K]
    N=[neg(a) for a in K]
    M=[[mul(a,b) for b in K] for a in K]
    add=lambda a,b:A[a][b]
    neg=lambda a:N[a]
    mul=lambda a,b:M[a][b]
    sub=lambda a,b:A[a][N[b]]
    sm=lambda *z:__import__('functools').reduce(add,z,0)
    assert all(0 not in M[a][1:] for a in K[1:])
    if p==2:
        pi=lambda a:digits[a][2]
        sec=lambda mu:mu*4
        X=tuple(range(8))
        r=(1,2);s=(9,3)
        hf=lambda v:2 if v==3 else 0
    else:
        pi=lambda a:digits[a][1]
        sec=lambda mu:mu*3
        X=tuple(range(9))
        r=(1,2,1);s=tuple(add(y,11) for y in r) # 11 = z²−1 in F27
        hf=lambda v:mul(v,v)  # −1/2 = 1 mod3
    T=tuple(a for a in K if pi(a)==0)
    V=tuple(range(p*p))
    assert all(pi(mul(s[t],v))==pi(mul(r[t],v)) for t,v in product(range(p),V))
    I=tuple(sorted({min(add(x,v) for v in X) for x in K}))
    assert len(I)*len(X)==Q and len(I)>1
    point_locs={}
    for t,x1 in product(range(p),X):
        x_c=min(add(x1,mul(r[t],v)) for v in V)
        vv=[v for v in V if add(x_c,mul(r[t],v))==x1]
        assert len(vv)==1
        point_locs[t,x1]=x_c,vv[0]
    assert len({mul(r[t],next(u for u in K if mul(s[t],u)==1)) for t in range(p)})>1
    w=3
    def lane(v,ell):
        return (digits[v][0]+ell*digits[v][1])%p
    lut={}
    keys=set()
    for (t,x1),(x_c,v) in point_locs.items():
        U=mul(s[t],r[t])
        offs={u:sm(neg(mul(mul(s[t],x_c),sub(u,v))),mul(U,sub(hf(u),hf(v)))) for u in V}
        sch=sec((pi(x1)-t)%p)
        pa=[(v,w-1,1)]
        pb=[(v,w-1,-1)]
        groups=[]
        common_lanes={}
        for ell in range(w-1):
            opts=[(u,ell,1) for u in V if lane(u,ell)==lane(v,ell)]
            groups.append(opts)
            for u,_,_ in opts:
                if u==v:continue
                assert u not in common_lanes
                common_lanes[u]=ell
        for u,ell in common_lanes.items():
            pa.append((u,ell,1));pb.append((u,ell,1))
        err=Counter()
        for G in groups:
            for (u,l,i),(z,lp,j) in product(G,repeat=2):err[u,z,l,lp]+=1
        for (u,l,i),(z,lp,j) in product(pa,pb):err[u,z,l,lp]-=i*j
        for ell in range(w):err[v,v,ell,ell]-=1
        ka=[];kb=[];kd=[]
        for gate in [pa,*groups]:
            spec=[]
            for u,l,c in gate:
                x_u=add(x_c,mul(r[t],u))
                sv=mul(s[t],sub(u,v))
                mu=pi(add(sch,sv))
                dh=sm(sv,sch,neg(sec(mu)))
                assert dh in T
                spec.append((mu,l,dh,offs[u],c,u))
            ka.append(spec)
        for gate in [pb,*groups]:
            spec=[]
            for u,l,c in gate:
                x_u=add(x_c,mul(r[t],u))
                sv=mul(s[t],sub(u,v))
                shift=add(offs[u],mul(add(sch,sv),x_u))
                spec.append((x_u,l,shift,c,u))
            kb.append(spec)
        for (u,z,l,lp),c in err.items():
            if not c:continue
            assert u!=z and c in (-1,1)
            x_z=add(x_c,mul(r[t],z))
            sv=mul(s[t],sub(u,v))
            tau=(t+pi(mul(r[t],sub(z,u))))%p
            secK=sec((pi(x_z)-tau)%p)
            dh=sm(sv,sch,neg(secK))
            e=mul(U,sm(mul(sub(z,u),z),hf(z),neg(hf(u))))
            assert x_z in X and dh in T
            k=(tau,e,l,lp,x_z)
            keys.add(k);kd.append((k,dh,offs[u],-c,u,z))
        lut[t,x1]=ka,kb,kd,offs,sch
    assert any(k[0]!=t for (t,x1),(_,_,d,_,_) in lut.items() for k,*_ in d)
    assert all(lut[t,x1][0][0] and lut[t,x1][1][0] for t,x1 in lut)

    rand=Random(60125+p)
    inpA={z:tuple(rand.randrange(ring) for i in range(4)) for z in product(K,K,range(w))}
    inpB={z:tuple(rand.randrange(ring) for i in range(4)) for z in product(K,K,range(w))}
    plus=lambda x,y:tuple((a+b)%ring for a,b in zip(x,y))
    scale=lambda c,x:tuple(c*a%ring for a in x)
    MM=lambda a,b:tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%ring for i,j in product(range(2),repeat=2))
    def msum(xs):
        a=(0,)*4
        for x in xs:a=plus(a,x)
        return a
    assert any(MM(inpA[i],inpB[i])!=MM(inpB[i],inpA[i]) for i in inpA)
    bank={}
    shares={}
    wrong_chirp=0
    seen=set()
    counts=Counter()
    for x0,t,x1,H,bc in product(I,range(p),X,T,K):
        x_c,v=point_locs[t,x1]
        ka,kb,kd,offs,sch=lut[t,x1]
        def phys(u):
            x_u=add(x_c,mul(r[t],u))
            a=sm(x0,sch,H,mul(s[t],sub(u,v)))
            x=add(x0,x_u)
            b=sub(add(bc,offs[u]),mul(a,x0))
            return a,x,b
        def readA(row):
            a,x=add(x0,add(sch,H)),add(x0,x1)
            vals=[]
            for mu,l,dh,db,c,u in row:
                a1=sm(x0,sec(mu),H,dh)
                b1=sub(add(bc,db),mul(a1,x0))
                ap,xp,bp=phys(u)
                assert (a1,b1)==(ap,bp)
                vals.append(scale(c,inpA[a1,b1,l]))
                counts['A_locations']+=1
            return msum(vals)
        def readB(row):
            vals=[]
            for z,l,db,c,u in row:
                xp=add(x0,z)
                yp=sm(bc,db,mul(add(x0,H),z))
                ap,x,q=phys(u)
                assert (xp,yp)==(x,add(mul(ap,x),q))
                vals.append(scale(c,inpB[xp,yp,l]))
                counts['B_locations']+=1
            return msum(vals)
        a,x,b=phys(v)
        y=add(mul(a,x),b)
        assert (a,x,b) not in seen;seen.add((a,x,b))
        priv=MM(readA(ka[0]),readB(kb[0]))
        extra=[]
        for ell in range(w-1):
            ac,xc,b0=phys(0)
            zkey=(ac,xc,b0,ell,lane(v,ell))
            val=MM(readA(ka[1+ell]),readB(kb[1+ell]))
            if zkey in shares:assert shares[zkey]==val
            else:shares[zkey]=val
            extra.append(val)
        for key,dh,db,c,u,z in kd:
            tau,e,l,lp,xz=key
            Bkey=(x0,key,add(H,dh),add(bc,db))
            a1=sm(x0,sec((pi(xz)-tau)%p),H,dh)
            b1=sub(add(bc,db),mul(a1,x0))
            x1p=add(x0,xz); y1=sm(mul(a1,x1p),b1,e)
            au,xu,bu=phys(u);az,xz1,bz=phys(z)
            assert (a1,b1,x1p,y1)==(au,bu,xz1,add(mul(az,xz1),bz))
            if x0 and sub(u,v) and mul(x0,mul(s[t],sub(u,v))):wrong_chirp+=1
            if Bkey not in bank:bank[Bkey]=MM(inpA[a1,b1,l],inpB[x1p,y1,lp])
            extra.append(scale(c,bank[Bkey]))
            counts['exact_bank_use_locations']+=1
        calc=plus(msum(extra),scale(-1,priv))
        answer=msum(MM(inpA[a,b,l],inpB[x,y,l]) for l in range(w))
        assert calc==answer
        counts['verified_ordered_outputs']+=1
    assert len(seen)==Q**3 and len(shares)==(w-1)*Q**3//p and wrong_chirp>0
    return dict(p=p,label_order=Q,data=f'M2(Z/{ring})',lanes=w,batch_columns=len(I),
        small_shift_space=len(X),group_size=len(T)*Q,distinct_mixed_bank_labels=len(keys),
        distinct_physical_bank_products=len(bank),shared_products=len(shares),
        failures_mutant_without_chirp=wrong_chirp,**counts)
out=[run(2,4,(1,1,0,0),10),run(3,3,(1,1,0),15)]
Path(__file__).with_name('RR-ASYMMETRIC-STEERING-ALL-DEGREE-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

