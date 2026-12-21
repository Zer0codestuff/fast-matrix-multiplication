from collections import Counter
from itertools import product
from json import dumps
from math import prod
from random import Random

class Field:
    def __init__(self,p):self.p=p
    def plus(self,a,b):return a^b if self.p==8 else (a+b)%self.p
    def scale(self,j,a):return a*(j%2) if self.p==8 else (j*a)%self.p
    def mul(self,a,b):
        if self.p!=8:return (a*b)%self.p
        x=0
        while b:
            if b&1:x^=a
            a<<=1
            if a&8:a^=0b1011
            b>>=1
        return x
    def inv(self,a):
        assert a!=0
        return next(b for b in range(1,self.p) if self.mul(a,b)==1)
    def sum(self,vals):
        a=0
        for b in vals:a=self.plus(a,b)
        return a
    def prod(self,vals):
        a=1
        for b in vals:a=self.mul(a,b)
        return a

def fixture(p,order,blocks,seed):
    F0=Field(p)
    n=sum(blocks);E=order-1
    offset=[sum(blocks[:i]) for i in range(len(blocks))]
    unit=tuple(int(i in offset) for i in range(n))
    zero=(0,)*n
    rng=Random(seed)
    weights=[rng.randrange(p) for _ in range(n)]
    for h,d in zip(offset,blocks):weights[h+d-1]=rng.randrange(1,p)
    socle=tuple(F0.inv(weights[blocks[0]-1]) if i==blocks[0]-1 else 0 for i in range(n))
    def Aprod(x,y):
        z=[]
        for h,d in zip(offset,blocks):
            z.extend(F0.sum(F0.mul(x[h+j],y[h+i-j]) for j in range(i+1)) for i in range(d))
        return tuple(z)
    def Aadd(x,y):return tuple(F0.plus(a,b) for a,b in zip(x,y))
    def Ascale(c,x):return tuple(F0.mul(c,a) for a in x)
    def lf(x):return F0.sum(F0.mul(a,b) for a,b in zip(weights,x))
    def Bprod(x,y):
        out=[]
        for i in range(E):
            z=zero
            for j in range(i+1):z=Aadd(z,Aprod(x[j],y[i-j]))
            out.append(z)
        return tuple(out)
    def Vadd(x,y,c):return tuple(F0.plus(a,F0.mul(c,b)) for a,b in zip(x,y))
    absolute=[[(tuple(rng.randrange(p) for _ in range(n))) for _ in range(2)]
              for _ in range(order)]
    if seed%2==0:
        absolute[0]=[(0,)+x[1:] for x in absolute[0]]
    fs=[]
    ks=[]
    for table in absolute:
        rr=tuple(x[0] for x in table)
        candidates=(tuple(F0.mul(c,t) for t in rr) for c in range(1,p)) if any(rr) else product(range(p),repeat=2)
        f=next(z for z in candidates if any(z) and
               all(any(F0.plus(x[h],a) for x,a in zip(table,z)) for h in offset))
        residue=tuple(F0.plus(a,b) for a,b in zip(rr,f))
        j=next(i for i,a in enumerate(f) if a)
        k=F0.mul(residue[j],F0.inv(f[j]))
        assert k and residue==tuple(F0.mul(k,b) for b in f)
        assert any(all(F0.sum(F0.mul(c,F0.plus(table[j][h],f[j])) for j,c in enumerate(v))
                       for h in offset) for v in product(range(p),repeat=2))
        fs.append(f);ks.append(k)
    C=[]
    for i,table in enumerate(absolute):
        M=F0.inv(F0.prod(k for j,k in enumerate(ks) if j!=i))
        eta=(-1)**order
        v=[]
        for j,x in enumerate(table):
            f=fs[i][j]
            b=[Aadd(x,Ascale(f,unit)), Ascale(F0.scale(-1,f),unit)]+[zero]*(E-2)
            g=F0.scale(-eta,lf(x))
            if i==0:g=F0.plus(g,F0.scale(-(order-1)*eta,F0.mul(lf(unit),f)))
            b[-1]=Aadd(b[-1],Ascale(F0.mul(M,g),socle))
            v.append(tuple(b))
        C.append(v)
    nonzero=0
    for idx in product(range(2),repeat=order):
        a=unit;b=(unit,)+(zero,)*(E-1)
        for i,j in enumerate(idx):
            a=Aprod(a,absolute[i][j]);b=Bprod(b,C[i][j])
        v=lf(a)
        assert F0.sum(lf(z) for z in b)==v
        nonzero+=bool(v)
    return dict(field=p,order=order,factors=blocks,tensor_coefficients=2**order,
                nonzero=nonzero,algebra_dimension=n,regular_extension_dimension=n*E)

def cw4(q,trim):
    S=((0,1),(0,2),(0,3));Sc=tuple(tuple(x for x in range(4) if x not in y) for y in S)
    def code(w,s):
        u,v=(w[a]-1 for a in s)
        return q*u+v
    tags=[]
    for i in range(3):
        labels={}
        for w in product(range(q+1),repeat=4):
            s=tuple(j for j,x in enumerate(w) if x)
            if len(s)==4:
                u,v=code(w,S[i]),code(w,Sc[i])
                if max(u,v)<trim:labels[w]=(0,u,v)
            elif s==S[(i-1)%3] and (u:=code(w,s))<trim:labels[w]=(1,u)
            elif s==Sc[(i+1)%3] and (u:=code(w,s))<trim:labels[w]=(2,u)
        tags.append(labels)
    src=[tuple(0 if i==j else z for i in range(3)) for j in range(3) for z in range(1,q+1)]
    B=Counter()
    for p in product(src,repeat=4):
        rows=tuple(tags[j].get(tuple(w)) for j,w in enumerate(zip(*p)))
        if None not in rows:B[rows]+=1
    want=Counter()
    for r,u,v in product(range(3),range(trim),range(trim)):
        rows=[None]*3
        rows[r]=(0,u,v);rows[(r+1)%3]=(1,u);rows[(r-1)%3]=(2,v)
        want[tuple(rows)]=1
    assert B==want
    return dict(q=q,N=trim,source_actual_cactus=(q+2)**4,target_cactus_lower=2*trim**2+trim,
                sparse_visits=len(src)**4,compared_coefficients=len(want))

checks=[]
for z,p in enumerate((5,7,8)):
    for j,m in enumerate((3,4,5,6,7)):
        for k,blocks in enumerate(((1,),(2,),(3,1),(2,1,2))):
            checks.append(fixture(p,m,blocks,5*z+11*j+k+30))
assert 2*121**2+121==29403>13**4==28561
print(dumps(dict(regularization=checks,sharp_family=[cw4(q,n) for q,n in ((1,1),(2,3),(3,9),(6,36),(11,121))]),
           indent=2,sort_keys=True))
