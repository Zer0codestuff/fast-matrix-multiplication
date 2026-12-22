"""Exact finite vector offsets, tensor-site identification, and ordered circuit replay."""
from itertools import product, combinations
from pathlib import Path
from random import Random
from collections import defaultdict, Counter
import json
from replay_rr_product_palette import Field, zadd, zscale, zmul

MONEY=(0,0,0,0)

def literal_power(H,p=2):
    # Independent Cartesian product of base scalar-tensor monomials.
    base=[(a,b,x,(a*x+b)%p,l) for a,b,x,l in product(range(p),range(p),range(p),range(2))]
    left=set()
    for seq in product(base,repeat=H):
        a,b,x,y,l=map(tuple,zip(*seq,strict=True))
        left.add(((a,b),l,(x,y),l,((a,b),(x,y))))
    assert len(left)==(p**3*2)**H
    values=list(product(range(p),repeat=H)); right=set()
    for a,b,x in product(values,repeat=3):
        y=tuple((aj*xj+bj)%p for aj,xj,bj in zip(a,x,b,strict=True))
        for l in product(range(2),repeat=H):
            right.add(((a,b),l,(x,y),l,((a,b),(x,y))))
    assert left==right
    return dict(H=H,base_Q=p,exact_tensor_monomials=len(left))

def check(p,m,H,S,d,w,roles,power_mode):
    F=Field(p,m,702007+p+m);add,sub,mul,sc=F.add,F.sub,F.mul,F.sc
    R=Random(69213+p+m+H+S+d)
    zero=F.vec(0);one=F.vec(1);G=sum(len(f)-1 for f in roles); n=len(roles)
    a_degree=m-G; code=list(product(range(p), repeat=d)); k=len(code)
    assert a_degree+G-1==m-1
    def Vadd(a,b):return tuple(add(x,y) for x,y in zip(a,b,strict=True))
    def Vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b,strict=True))
    def Vsc(c,a):return tuple(sc(c,x) for x in a)
    def Vmul(a,b):return tuple(mul(x,y) for x,y in zip(a,b,strict=True))
    def zeroV(l):return (zero,)*l
    def dot(u,v):
        ret=zeroV(S)
        for mu0,uj,vj in zip(mu,u,v,strict=True):
            c=mul(uj,vj);ret=Vadd(ret,tuple(mul(c,muj) for muj in mu0))
        return ret
    def Pi(v):return sum((F.rem(v,f) for f in roles),())
    section={Pi(F.vec(i)):F.vec(i) for i in range(p**G)}
    assert len(section)==p**G
    ts=list(product(range(p),repeat=G))
    Fibs=defaultdict(list)
    for i in range(1,p**(a_degree+1)):
        f=F.vec(i);Fibs[Pi(f)].append(f)
    # Independent complete count of physical (a,x) per each scalar type.
    hist=Counter(sub(Pi(F.vec(x)),Pi(F.vec(a))) for a,x in product(range(F.q),repeat=2))
    assert set(hist.values())=={F.q**2//(p**G)}
    key=lambda t:t if p==2 else tuple((-x if i%2==0 else x)%3 for i,x in enumerate(t))
    palette={}
    for t in ts:
        f=Fibs[key(t)];assert f
        options={mul(s,r):(s,r) for s,r in product(f,repeat=2)}
        # Deliberately keep alternatives to 1 in the fixture.
        u=R.choice(sorted(set(options)-{one})) if set(options)-{one} else one
        palette[t]=(u,*options[u])
    assert len({u for u,s,r in palette.values() if u!=one})>0
    if power_mode:
        assert H==S and w==2**H
        mu=[tuple(one if j==l else zero for l in range(S)) for j in range(H)]
    else:
        mu=[tuple(F.vec((3*j+5*l+1)%F.q) for l in range(S)) for j in range(H)]
        assert any(sum(x!=zero for x in row)>1 for row in mu) or S==1
    def word(z):
        prefix=tuple(((z[i]+z[i+1])%p if i+1<d else z[i]) for i in range(d))
        tail=tuple((z[i%d]+z[(i+1)%d])%p for i in range(n*H-d))
        assert len(prefix+tail)==n*H
        return prefix+tail
    def lift(z):
        c=word(z); vs=[]
        for j in range(H):
            residue=sum(((c[j*n+i],)+(0,)*(len(f)-2) for i,f in enumerate(roles)),())
            vs.append(section[residue])
        return tuple(vs)
    V=[lift(z) for z in code];assert len(set(V))==k
    basis=[lift(tuple(int(i==j) for j in range(d))) for i in range(d)]
    assert any(sum(x!=zero for x in e)>1 for e in basis)
    if d==2:
        fadd=lambda a,b:(a+b)%p
        fmul=lambda a,b:a*b%p
        coords=lambda x:(x//p,x%p)
    else:
        J=Field(p,d//2,33+d);Jq=J.q
        def enc(v):return sum(x*p**i for i,x in enumerate(v))
        fadd=lambda a,b:enc(J.add(J.vec(a),J.vec(b)))
        fmul=lambda a,b:enc(J.mul(J.vec(a),J.vec(b)))
        coords=lambda x:(x//Jq,x%Jq)
    K=int(k**.5);assert K*K==k and w-1<=K
    def label(i,axis):
        a0,a1=coords(i)
        return fadd(fmul(a0,axis),a1)
    groups=[[tuple(j for j in range(k) if label(j,axis)==val) for val in range(K)] for axis in range(w-1)]
    checked=Counter()
    for trial in range(2 if k>16 else 5):
        t=tuple(R.choice(ts) for _ in range(H)); u,s,r=map(tuple,zip(*(palette[z] for z in t),strict=True))
        for j in range(H):
            assert mul(s[j],r[j])==u[j] and Pi(s[j])==Pi(r[j])==key(t[j])
        a0=tuple(F.vec(R.randrange(F.q)) for _ in range(H))
        x0=tuple(F.vec(R.randrange(F.q)) for _ in range(H))
        x0=tuple(add(x,section[sub(add(Pi(a),z),Pi(x))]) for a,x,z in zip(a0,x0,t,strict=True))
        beta=tuple(F.vec(R.randrange(F.q)) for _ in range(S))
        def B(u0,v0):return dot(Vmul(u,u0),v0)
        if p==3:
            H0=lambda v,z:Vsc(1,B(v,v)) # -1/2 = 1
        else:
            bet=[(i,j,B(basis[i],basis[j])) for i,j in combinations(range(d),2)]
            def H0(v,z):
                res=zeroV(S)
                for i,j,q in bet:
                    if z[i] and z[j]:res=Vadd(res,q)
                return res
        hs=[H0(v,z) for v,z in zip(V,code,strict=True)]
        rows=[];cols=[]
        for i,v in enumerate(V):
            a,x=Vadd(a0,Vmul(s,v)),Vadd(x0,Vmul(r,v))
            b=Vadd(Vsub(beta,dot(Vmul(s,v),x0)),hs[i])
            y=Vadd(b,dot(a,x));rows.append((a,b));cols.append((x,y))
            assert tuple(sub(Pi(xj),Pi(aj)) for aj,xj in zip(a,x,strict=True))==t
        assert len(set(rows))==len(set(cols))==k
        for i,j in product(range(k),repeat=2):
            if i==j:continue
            av,bv=rows[i];xv,yv=cols[j];v,z=Vsub(V[j],V[i]),sub(code[j],code[i])
            off=Vsub(Vsub(yv,bv),dot(av,xv))
            if p==3:want=Vsc(2,B(v,v))
            else:
                want=Vadd(B(v,v),H0(v,z))
                for line in range(d):
                    if z[line] and code[i][line]:want=Vadd(want,B(basis[line],basis[line]))
            assert off==want
            aT=tuple(sub(Pi(xj),Pi(aj)) for aj,xj in zip(av,xv,strict=True)); c=word(z)
            for co in range(H):
                pos=0
                for ll,f in enumerate(roles):
                    c0=c[co*n+ll];b0=len(f)-1
                    if p==2 and c0:assert not any(aT[co][pos:pos+b0])
                    elif p==3 and c0:assert aT[co][pos+c0-1]==0
                    pos+=b0
            checked['all_physical_crosses']+=1
        A=[[[R.randrange(-2,3) for _ in range(4)] for lane in range(w)] for i in range(k)]
        B0=[[[R.randrange(-2,3) for _ in range(4)] for lane in range(w)] for i in range(k)]
        bank={}
        def correction(aa,bb):
            z=MONEY
            for (j,hj,sj),(l,hl,sl) in product(aa,bb):
                if j==l:continue
                key0=(rows[j],cols[l],hj,hl)
                if key0 not in bank:bank[key0]=zmul(A[j][hj],B0[l][hl])
                z=zadd(z,zscale(sj*sl,bank[key0]))
                checked['bank_uses']+=1
            return z
        def eval_gate(a,b):
            aa=zadd(*(zscale(s0,A[j][h0]) for j,h0,s0 in a))
            bb=zadd(*(zscale(s0,B0[j][h0]) for j,h0,s0 in b))
            checked['private_tape_products']+=1
            return zadd(zmul(aa,bb),zscale(-1,correction(a,b)))
        shared={}
        for h0 in range(w-1):
            for val in range(K):
                ls=[(j,h0,1) for j in groups[h0][val]]
                shared[h0,val]=eval_gate(ls,ls)
        for i in range(k):
            ks=[(i,w-1,1)]+[(j,h0,1) for h0 in range(w-1) for j in groups[h0][label(i,h0)] if j!=i]
            assert len({j for j,h0,s0 in ks})==len(ks)
            ls=[(j,h0,(-1 if j==i else s0)) for j,h0,s0 in ks]
            out=zadd(*(shared[h0,label(i,h0)] for h0 in range(w-1)),zscale(-1,eval_gate(ks,ls)))
            assert out==zadd(*(zmul(A[i][l],B0[i][l]) for l in range(w)))
            checked['exact_ordered_M2Z_outputs']+=1
        checked['literal_bank_keys']+=len(bank)
    assert checked['bank_uses']>checked['literal_bank_keys']
    return dict(p=p,Q=F.q,H=H,S=S,d=d,k=k,w=w,power_mode=power_mode,
                palette_scales=len({u for u,s,r in palette.values()}),
                global_generator=True,**checked)

if __name__=="__main__":
    r={
        'exact_power_tensor_monomials':[literal_power(h) for h in (2,3)],
        'vector_intercept_replays':[
            check(2,4,2,2,4,4,[(0,1),(1,1)],True),
            check(2,4,3,3,6,8,[(0,1),(1,1)],True),
            check(3,5,2,2,2,4,[(1,0,1)],True),
            check(3,5,3,2,2,3,[(1,0,1)],False),
        ]
    }
    print(r)
    (Path(__file__).parent/'RR-VECTOR-INTERCEPT-GLOBAL-CODE-POWER-REPLAY.json').write_text(json.dumps(r,indent=2)+'\n')
