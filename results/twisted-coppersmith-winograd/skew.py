#!/usr/bin/env python3
"""Exact stdlib supporting replays. No floating point or solver."""
from collections import defaultdict
import itertools, random, json

def target(m):
    q=2*m; out={}
    for i in range(1,m+1):
        for a in itertools.permutations((0,i,i+m)):
            sign=(-1)**sum(a[k]>a[l] for k in range(3) for l in range(k+1,3))
            out[a]=sign
    return out

def atom_tape(m):
    # factors sparse [physical coordinate: (exponent, coeff)], scalar Laurent
    zero={0:(0,1)}
    for i in range(1,m+1):
        j=i+m
        def f(a,d,s):return {0:(0,1),a:(d,s)}
        yield {-3:1}, (f(i,2,1),f(i,2,-1),f(j,1,-1))
        yield {-3:1}, (f(i,2,-1),f(j,1,-1),f(i,2,1))
        yield {-3:1}, (f(j,1,-1),f(i,2,1),f(i,2,-1))
    h={0:(0,1),**{i:(3,1)for i in range(m+1,2*m+1)}}
    yield {-5:1},(h,h,h)
    yield {-3:-3*m,-5:-1},(zero,zero,zero)

def expand(m):
    out=defaultdict(int)
    for s,fs in atom_tape(m):
        for coords in itertools.product(*(f.items() for f in fs)):
            inds=tuple(i for i,_ in coords)
            ex=sum(a[0]for _,a in coords)
            coeff=coords[0][1][1]*coords[1][1][1]*coords[2][1][1]
            for d,x in s.items():out[ex+d,inds]+=coeff*x
    low={k:v for (d,k),v in out.items()if d==0 and v}
    assert low==target(m)
    assert not any(v for (d,k),v in out.items()if d<0)
    return len(out),sum(1 for d,k in out if d==0)

def dot(a,b):return (a&b).bit_count()%2
def frame2(m):
    q=2*m;r=q+2;ones=(1<<r)-1
    H=[(1<<i)|(1<<(r-1))for i in range(r-1)]
    pairs=[]
    while len(pairs)<m:
        i,j=next((i,j)for i in range(len(H))for j in range(i+1,len(H))if dot(H[i],H[j]))
        a,b=H[i],H[j];pairs.append((a,b))
        H=[v^(a if dot(v,b)else 0)^(b if dot(v,a)else 0)for v in H if v not in (a,b)]
    X=[ones]+[a for a,b in pairs]+[b for a,b in pairs]
    for i in range(1,q+1):
        assert not dot(X[i],ones)
        for j in range(1,q+1):
            assert dot(X[i],X[j])==int(abs(i-j)==m)
    tar=target(m);checked=0
    for i in range(q+1):
        for j in range(q+1):
            for k in range(q+1):
                if i and j and k:continue
                coef=(X[i]&X[j]&X[k]).bit_count()%2
                assert coef==tar.get((i,j,k),0)%2
                checked+=1
    return checked

def rank2(rows):
    B={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p in B:x^=B[p]
            else:B[p]=x;break
    return len(B)
def koszul2(m):
    n=2*m+1;tar=target(m);pairs=list(itertools.combinations(range(n),2));idx={a:i for i,a in enumerate(pairs)}
    C=[0]*(n*n)
    for (a,b,c),v in tar.items():
        for j in range(n):
            if a!=j:C[j*n+b]^=1<<(idx[tuple(sorted((a,j)))]*n+c)
    r=rank2(C)
    assert r>=(n-1)*(n+1)
    return r

# sparse Laurent polynomials: deliberately no general rational-function package
def add(a,b,neg=False):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,0)+(-v if neg else v)
    return {k:v for k,v in c.items()if v}
def mul(a,b):
    c=defaultdict(int)
    for k,v in a.items():
        for i,x in b.items():c[k+i]+=v*x
    return {k:v for k,v in c.items()if v}
def shift(a,d,c):return {k+d:v*c for k,v in a.items()if v*c}
def scale(a,v):return {k:x*v for k,x in a.items()if x*v}
def evalf(f,x):return {d:sum(v*x[i]for i,(e,v)in f.items()if e==d) for d in {a[0]for a in f.values()}}
def val(a):return min(a)if a else float('inf')
def grad_atom(s,fs,x,n):
    ev=[evalf(f,x)for f in fs]
    lam=mul(mul(mul(s,ev[0]),ev[1]),ev[2])
    G=[]
    for j,f in enumerate(fs):
        # partial contraction vector before any normalization
        others=[ev[i]for i in range(3)if i!=j];fac=mul(mul(s,others[0]),others[1])
        G.append([shift(fac,*f[i])if i in f else {}for i in range(n)])
    return lam,G
def valuation_repair(m):
    n=2*m+1;x=[1]+[i+2 for i in range(2*m)]
    G=[[{}for _ in range(n)]for j in range(3)];H={}
    p=None;lam=None
    for s,fs in atom_tape(m):
        l,A=grad_atom(s,fs,x,n)
        if p is None:lam,p=l,A
        H=add(H,l)
        for j in range(3):
            for i in range(n):G[j][i]=add(G[j][i],A[j][i])
    assert val(H)>=1 and all(val(a)>=1 for l in G for a in l)
    z=add(lam,H,True);assert val(z)==val(lam)<=0
    P=[[add(a,b,True)for a,b in zip(r,g)]for r,g in zip(p,G)]
    for r in P:
        v={}
        for a,b in zip(r,x):v=add(v,scale(a,b))
        assert v==z
    old2=mul(lam,lam);new2=mul(z,z);den=mul(old2,new2)
    count=0
    for i,j,k in itertools.product(range(n),repeat=3):
        new=mul(old2,mul(mul(P[0][i],P[1][j]),P[2][k]))
        old=mul(new2,mul(mul(p[0][i],p[1][j]),p[2][k]))
        assert val(add(new,old,True))>=val(den)+1
        count+=1
    return count

def mat(A,B,p):
    BT=list(zip(*B))
    return [[sum(x*y for x,y in zip(a,b))%p for b in BT]for a in A]
def tr(A):return list(map(list,zip(*A)))
def rank(A,p):
    A=[list(map(lambda z:z%p,a))for a in A];r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A))if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];inv=pow(A[r][j],-1,p);A[r]=[v*inv%p for v in A[r]]
        for k in range(r+1,len(A)):
            d=A[k][j]
            if d:A[k]=[(a-d*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
def inv(A,p):
    n=len(A);B=[list(a)+[int(i==j)for j in range(n)]for i,a in enumerate(A)]
    for j in range(n):
        k=next((k for k in range(j,n)if B[k][j]%p),None)
        if k is None:return None
        B[j],B[k]=B[k],B[j];d=pow(B[j][j]%p,-1,p);B[j]=[x*d%p for x in B[j]]
        for k in range(n):
            if k!=j:
                d=B[k][j]%p;B[k]=[(x-d*y)%p for x,y in zip(B[k],B[j])]
    return [a[n:]for a in B]
def minus(A,B,p):return [[(a-b)%p for a,b in zip(x,y)]for x,y in zip(A,B)]
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
def lin(a,d,p):return [x*y%p for x,y in zip(a,d)]
def prod(a,b,p):return sum(x*y for x,y in zip(a,b))%p
def finite(m,p,rng):
    n=2*m+1;r=3*m+2;x=[1]+[rng.randrange(p)for _ in range(2*m)]
    t=rng.randrange(1,p)
    terms=[]
    for s,fs in atom_tape(m):
        lam=sum(v*pow(t,d,p)for d,v in s.items())%p
        if not lam:return None
        fac=[]
        for f in fs:
            v=[0]*n
            for i,(d,c)in f.items():v[i]=c*pow(t,d,p)%p
            h=prod(v,x,p)
            if not h:return None
            lam=lam*h%p;v[0]=h
            fac.append([z*pow(h,-1,p)%p for z in v])
        terms.append((lam,fac))
    def gradients(terms):
        return [[sum(l*f[j][i]for l,f in terms)%p for i in range(n)]for j in range(3)]
    G=gradients(terms);H=G[0][0];assert G[1][0]==G[2][0]==H
    a=next((i for i,(l,f)in enumerate(terms)if (l-H)%p),None)
    if a is None:return None
    lam,fac=terms[a];s=(lam-H)%p;si=pow(s,-1,p)
    terms[a]=(s,[[(lam*v-g)*si%p for v,g in zip(f,gg)]for f,gg in zip(fac,G)])
    assert not any(any(g)for g in gradients(terms))
    BV=[[l*f[1][i]%p for l,f in terms]for i in range(n)]
    CV=[[f[2][i]for i in range(n)]for l,f in terms]
    U0=BV[1:];V=[c[1:]for c in CV];M0=mat(U0,V,p);MI=inv(M0,p)
    if MI is None:return None
    U=mat(MI,U0,p);E=minus(eye(r),mat(V,U,p),p)
    assert mat(U,V,p)==eye(n-1) and mat(E,E,p)==E
    b=BV[0];c=[a[0]for a in CV]
    assert not any(mat([b],V,p)[0]) and not any(x[0]for x in mat(U,[[z]for z in c],p))
    assert prod(b,c,p)==0
    if not any(b)or not any(c):return None
    DD=[[f[0][i]for l,f in terms]for i in range(1,n)]
    assert all(not prod(b,lin(d,c,p),p)for d in DD)
    left=mat([lin(b,d,p)for d in DD],E,p)
    right=mat(E,tr([lin(c,d,p)for d in DD]),p)
    K=mat(left,right,p)
    assert rank(K,p)<=r-(n-1)-2
    v=mat([lin(b,d,p)for d in DD],V,p)
    u=mat(U,tr([lin(c,d,p)for d in DD]),p)
    Q=mat(v,u,p)
    assert minus(K,tr(K),p)==minus(tr(Q),Q,p)
    return rank(minus(K,tr(K),p),p)

def main():
    cnt={'laurent_slots':0,'degree0_slots':0,'binary_mask_coefficients':0,'binary_koszul':[],'pole_repair_coefficients':0,'finite_successes':0,'finite_full_skew':0,'finite_skew_identities':0}
    for m in (1,2,3,4,5,6,7,8,12,16,32,64):
        a,b=expand(m);cnt['laurent_slots']+=a;cnt['degree0_slots']+=b;cnt['binary_mask_coefficients']+=frame2(m)
        if m<=8:cnt['binary_koszul'].append([m,koszul2(m)])
        if m<=5:cnt['pole_repair_coefficients']+=valuation_repair(m)
    rng=random.Random(396814)
    for p in (3,5,17,101,1009):
        for m in (1,2,3,5,6,8):
            for _ in range(40):
                v=finite(m,p,rng)
                if v is not None:
                    cnt['finite_successes']+=1;cnt['finite_full_skew']+=v==2*m;cnt['finite_skew_identities']+=(2*m)**2
    assert cnt['finite_successes']>100 and cnt['finite_full_skew']>0
    print(json.dumps(cnt,indent=2,sort_keys=True))

if __name__=='__main__':main()
