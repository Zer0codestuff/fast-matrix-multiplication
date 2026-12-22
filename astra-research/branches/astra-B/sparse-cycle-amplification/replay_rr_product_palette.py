"""Exact finite product palettes, packed residue roles, and ordered masked outputs."""
from collections import defaultdict, Counter
from itertools import product, combinations
from pathlib import Path
from random import Random
import json

class Field:
    def __init__(self,p,m,seed):
        self.p=p;self.m=m;self.q=p**m
        r=Random(seed)
        while True:
            f=[r.randrange(p) for _ in range(m)]+[1]
            if not f[0]: continue
            self.f=f; x=(0,1)+(0,)*(m-2)
            z=x; ok=True
            for i in range(1,m+1):
                z=self.pow(z,p)
                if i<=m//2 and len(self.gcd(f,self.sub(z,x)))>1: ok=False;break
            if ok and z==x: break
    def vec(self,n,m=None):
        p=self.p
        return tuple((n//p**i)%p for i in range(self.m if m is None else m))
    def add(self,a,b):return tuple((a0+b0)%self.p for a0,b0 in zip(a,b,strict=True))
    def sub(self,a,b):return tuple((a0-b0)%self.p for a0,b0 in zip(a,b,strict=True))
    def sc(self,c,a):return tuple(c*a0%self.p for a0 in a)
    def rem(self,a,f):
        p=self.p; d=len(f)-1; r=list(a); iv=pow(f[-1],-1,p)
        for i in range(len(r)-1,d-1,-1):
            t=r[i]*iv%p
            if t:
                for j,u in enumerate(f):r[i-d+j]=(r[i-d+j]-t*u)%p
        return tuple((r+[0]*d)[:d])
    def gcd(self,a,b):
        def trim(z):
            z=list(z)
            while z and not z[-1]:z.pop()
            return z
        a,b=trim(a),trim(b)
        while b:a,b=b,trim(self.rem(a,b))
        return a
    def mul(self,a,b):
        p=self.p;r=[0]*(2*self.m-1)
        for i,u in enumerate(a):
            if u:
                for j,v in enumerate(b):
                    if v:r[i+j]=(r[i+j]+u*v)%p
        return self.rem(r,self.f)
    def pow(self,a,n):
        r=self.vec(1)
        while n:
            if n&1:r=self.mul(r,a)
            a=self.mul(a,a);n//=2
        return r

def zadd(*ms):return tuple(sum(s) for s in zip(*ms))
def zscale(c,a):return tuple(c*v for v in a)
def zmul(a,b):return tuple(sum(a[(i//2)*2+k]*b[i%2+k*2] for k in range(2)) for i in range(4))

def check(p,m,roles):
    F=Field(p,m,9090+p);mul,add,sub=F.mul,F.add,F.sub
    rng=Random(311+p);G=sum(len(f)-1 for f in roles)
    zero=F.vec(0);one=F.vec(1)
    def draw():return F.vec(rng.randrange(F.q))
    def mdraw():return tuple(rng.randrange(-3,4) for _ in range(4))
    assert zmul((0,1,0,0),(0,0,1,0))!=zmul((0,0,1,0),(0,1,0,0))
    def pi(a):return sum((F.rem(a,h) for h in roles),())
    bdeg=G-1;adeg=m-1-bdeg
    assert adeg+bdeg==m-1
    all_types=list(product(range(p),repeat=G))
    section={pi(F.vec(i)):F.vec(i) for i in range(p**G)}
    assert len(section)==len(all_types)
    fibres=defaultdict(list)
    for i in range(1,p**(adeg+1)):
        v=F.vec(i);fibres[pi(v)].append(v)
    # Position role table: one whole residue for binary, split degree-two into
    # +/- F3-coordinate for ternary. The selector maps t to a unique fibre.
    def key(t):return t if p==2 else tuple((-x if i%2==0 else x)%3 for i,x in enumerate(t))
    products={}
    max_bad_fraction_num=0
    for t in all_types:
        S=fibres[key(t)];C={};counts=Counter()
        for i,s in enumerate(S):
            for j in range(i,len(S)):
                r=S[j];u=mul(s,r);C[u]=(s,r)
                counts[u]+=1+(i!=j)
        assert S and len(C)>0 and sum(counts.values())==len(S)**2
        # Independently check the exact fourth-moment consequence at the level
        # of product multiplicities, without computing complex characters.
        L=F.q-1;N=len(S)
        assert L*sum(k*k for k in counts.values())-N**4<=F.q*N*L
        assert (L-len(C))*N**3<=F.q*L**2
        max_bad_fraction_num=max(max_bad_fraction_num,L-len(C))
        products[t]=C
    # Exclude old prescribed 1 deliberately: fresh product freedom is exercised.
    candidates=set(u for C in products.values() for u in C)-{one}
    todo=set(all_types);chart={};palette=[]
    while todo:
        n,u=max((sum(u in products[t] for t in todo),u) for u in candidates)
        assert n;palette.append(u)
        for t in sorted(todo):
            if u in products[t]:
                s,r=products[t][u];chart[t]=(u,s,r);todo.remove(t)
    B=[section[(1,)+(0,)*(G-1)]]
    code=list(product(range(p),repeat=len(roles)))
    E=[];idx=0
    for f in roles:
        E.append(section[(0,)*idx+(1,)+(0,)*(G-1-idx)])
        idx+=len(f)-1
    V=[]
    for z in code:
        v=zero
        for c,b in zip(z,E,strict=True):v=add(v,F.sc(c,b))
        V.append(v)
        ii=0
        for h,c in zip(roles,z,strict=True):
            assert pi(v)[ii:ii+len(h)-1]==(c,)+(0,)*(len(h)-2)
            ii+=len(h)-1
    assert len(set(V))==p**2
    W=3
    def h(v,z):
        if p==3:return F.sc(1,mul(v,v)) # -1/2 = 1 mod3
        return mul(E[0],E[1]) if all(z) else zero
    def agrees(a,b,ax):
        # RS affine words indexed by (slope, intercept), evaluated at ax∈Fp.
        return (a[0]*ax+a[1])%p==(b[0]*ax+b[1])%p
    count=0;rrchecks=0;cross=0;bank={};seen=set();dataA={};dataB={}
    for t,(u,s,r) in sorted(chart.items()):
        assert mul(s,r)==u and key(t)==pi(s)==pi(r)
        for z,v in zip(code,V,strict=True):
            ii=0
            for f,c in zip(roles,z,strict=True):
                w=len(f)-1
                correct=tuple(c*x%p for x in key(t)[ii:ii+w])
                assert pi(mul(s,v))[ii:ii+w]==correct==pi(mul(r,v))[ii:ii+w]
                ii+=w;rrchecks+=1
        ashift=[mul(s,v) for v in V];xshift=[mul(r,v) for v in V]
        for trial in range(5):
            a0=draw();x0=draw();wanted=add(pi(a0),t)
            x0=add(x0,section[sub(wanted,pi(x0))])
            beta=draw();rows=[];cols=[]
            for z,v,da,dx in zip(code,V,ashift,xshift,strict=True):
                a=add(a0,da);x=add(x0,dx)
                b=add(sub(beta,mul(x0,da)),mul(u,h(v,z)))
                y=add(mul(a,x),b)
                assert sub(pi(x),pi(a))==t
                assert ((a,b),(x,y)) not in seen;seen.add(((a,b),(x,y)))
                rows.append((a,b));cols.append((x,y))
                if (a,b) not in dataA:dataA[a,b]=[mdraw() for _ in range(W)]
                if (x,y) not in dataB:dataB[x,y]=[mdraw() for _ in range(W)]
            for i,j in product(range(len(V)),repeat=2):
                if i==j:continue
                a,b=rows[i];x,y=cols[j];v=sub(V[j],V[i]);z=sub(code[j],code[i])
                got=sub(sub(y,mul(a,x)),b)
                if p==3:want=mul(u,F.sc(2,mul(v,v))) # +1/2 = 2
                else:
                    corr=zero
                    for x0,j0,e in zip(code[i],z,E,strict=True):
                        if x0 and j0:corr=add(corr,mul(e,e))
                    want=mul(u,add(add(mul(v,v),h(v,z)),corr))
                assert got==want
                T=sub(pi(x),pi(a));ii=0
                for f,c in zip(roles,z,strict=True):
                    w=len(f)-1
                    if p==2 and c:assert not any(T[ii:ii+w])
                    if p==3 and c:assert T[ii+c-1]==0
                    ii+=w
                cross+=1
            A,B0=[[D[k] for k in ks] for D,ks in ((dataA,rows),(dataB,cols))]
            for i in range(len(V)):
                ks=[(i,2,1)]+[(j,h0,1) for h0 in range(2) for j in range(len(V))
                                if j!=i and agrees(code[i],code[j],h0)]
                ls=[(j,h0,(-1 if j==i else sgn)) for j,h0,sgn in ks]
                assert len(set(j for j,_,_ in ks))==len(ks)
                tabs=[(-1,ks,ls)]
                for h0 in range(2):
                    K=[(j,h0,1) for j in range(len(V)) if agrees(code[i],code[j],h0)]
                    tabs.append((1,K,K))
                ans=[]
                for sign,aa,bb in tabs:
                    ans.append(zscale(sign,zmul(zadd(*(zscale(s0,A[j][h0]) for j,h0,s0 in aa)),
                                          zadd(*(zscale(s0,B0[j][h0]) for j,h0,s0 in bb)))))
                    for (j,hj,sj),(l,hl,sl) in product(aa,bb):
                        if j==l:continue
                        key0=(rows[j],cols[l],hj,hl)
                        if key0 not in bank:bank[key0]=zmul(A[j][hj],B0[l][hl])
                        ans.append(zscale(-sign*sj*sl,bank[key0]))
                assert zadd(*ans)==zadd(*(zmul(A[i][h0],B0[i][h0]) for h0 in range(W)))
                count+=1
    return dict(p=p,m=m,Q=F.q,modulus=F.f,role_places=roles,fibre_codim=m-adeg-1+G,
                fibre_types=len(chart),palette_size=len(palette),palette_excludes_one=one not in palette,
                uncovered_if_product_one=sum(one not in C for C in products.values()),
                max_number_bad_products=max_bad_fraction_num,residue_multiplication_checks=rrchecks,
                cross_tests=cross,ordered_M2Z_outputs=count,bank_literal_keys=len(bank))

if __name__=="__main__":
    r=[check(2,11,[(1,1,1),(0,1)]),check(3,9,[(1,0,1),(2,1,1)])]
    print(r)
    (Path(__file__).parent/'RR-PRODUCT-PALETTE-AND-PACKED-ROLES-REPLAY.json').write_text(json.dumps(r,indent=2)+'\n')
