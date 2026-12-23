from collections import defaultdict
from itertools import product
from random import Random
import json

P127=2**127-1
P521=2**521-1
rng=Random(261223)
counts=defaultdict(int)

def pw(e,m):
    # Literal identity only for the replay's known moduli; production needs
    # ordinary square-and-multiply and does not assume special random primes.
    if m&(m+1)==0: e%=m.bit_length()
    if (m-1)&(m-2)==0: e%=2*((m-1).bit_length()-1)
    return pow(2,e,m)

def balanced(x,m):
    return (x+m//2)%m-m//2

def masked_by_pivots(u,v,a,b,cut,m,d,cap,strict=False):
    n=len(u)
    out=[[0]*n for _ in range(n)]
    for off in range(0,n,d):
        ks=list(range(off,min(n,off+d)))
        queries=defaultdict(set)
        for i,j in product(range(n),repeat=2):
            s=[(u[i][k]+v[k][j], k) for k in ks
               if (u[i][k]+v[k][j]>cut[i][j] if strict else u[i][k]+v[k][j]>=cut[i][j])]
            if s: queries[min(s)[1]].add((i,j))
        for piv, qs in queries.items():
            direct=defaultdict(int)
            columns=[]
            for k in ks:
                # After the predecessor/successor search, pivot ties qualify.
                order=sorted([(-(u[i][k]-u[i][piv]),0,i) for i in range(n)]
                           + [(-(v[piv][j]-v[k][j]),1,j) for j in range(n)])
                bins=[order[i:i+cap] for i in range(0,len(order),cap)]
                left_bins={}
                right_bins={}
                for idx, part in enumerate(bins):
                    for _,s,j in part:
                        (left_bins if s==0 else right_bins)[j]=idx
                    for t, (_,s1,i) in enumerate(part):
                        if s1: continue
                        for _,s2,j in part[t+1:]:
                            if s2 and (i,j) in qs:
                                direct[i,j]=(direct[i,j]+a[i][k]*b[k][j])%m
                for idx in range(len(bins)):
                    X=[a[i][k]%m if left_bins[i]==idx else 0 for i in range(n)]
                    Y=[b[k][j]%m if right_bins[j]>idx else 0 for j in range(n)]
                    columns.append((X,Y))
            for i,j in qs:
                r=(sum(x[i]*y[j] for x,y in columns)+direct[i,j])%m
                oracle=sum(a[i][k]*b[k][j] for k in ks
                           if u[i][k]+v[k][j]>=u[i][piv]+v[piv][j])%m
                assert r==oracle
                counts["pivot_selected_weighted_entries"]+=1
                out[i][j]=(out[i][j]+r)%m
    return out

def mod_scalar(terms,t,m):
    return sum(c*pw(e-t,m) for c,e in terms if e>=t)%m

def intsign(x):
    return (x>0)-(x<0)

def sign_suffix(terms,mod=mod_scalar):
    B=max(1,sum(abs(c) for c,e in terms))
    H=1<<(B-1).bit_length()
    h=H.bit_length()-1
    m=16*H+1
    L=min((e for c,e in terms),default=0)-h-2
    U=max((e for c,e in terms),default=0)+1
    def small(t):
        counts["suffix_queries"]+=1
        r=balanced(mod(terms,t,m),m)
        if abs(r)>2*H: return None
        return r if r%P127==mod(terms,t,P127) and r%P521==mod(terms,t,P521) else None
    if small(L)==0: return (0,None)
    assert small(L) is None and small(U)==0
    while U-L>1:
        t=(L+U)//2
        if small(t) is None: L=t
        else: U=t
    s=balanced(mod(terms,L,m),m)
    assert 2*H<abs(s)<=5*H
    return intsign(s),L+h

def independent_clusters(terms):
    # Groups are separated by gaps guaranteeing no crossing dominance.
    terms=sorted((e,c) for c,e in terms if c)
    C=sum(abs(c) for e,c in terms)
    gap=(C+1).bit_length()+2
    groups=[]
    for e,c in terms:
        if not groups or e-groups[-1][-1][0]>gap: groups.append([])
        groups[-1].append((e,c))
    buckets=[]
    for g in groups:
        a=g[0][0]
        v=sum(c<<(e-a) for e,c in g)
        if v:buckets.append((v,a))
    return buckets

def sign_cluster(terms):
    q=independent_clusters(terms)
    return intsign(q[-1][0]) if q else 0

def round_suffix(terms,q):
    sign,g=sign_suffix(terms)
    if not sign:return (0,0)
    def cmp(a,e):
        return sign*sign_suffix(terms+[(-sign*a,e)])[0]
    assert cmp(1,g)>0 and cmp(1,g+3)<0
    E=max(e for e in range(g,g+3) if cmp(1,e)>=0)
    p=E-q+1
    lo,hi=2**(q-1),2**q
    while hi-lo>1:
        mid=(lo+hi)//2
        if cmp(mid,p)>=0:lo=mid
        else:hi=mid
    r=cmp(2*lo+1,p-1)
    if r>0 or (r==0 and lo%2):lo+=1
    if lo==2**q:lo//=2;p+=1
    return sign*lo,p

def round_independent(terms,q):
    g=independent_clusters(terms)
    if not g:return (0,0)
    h=intsign(g[-1][0])
    S=h*g[-1][0]
    k=g[-1][1]
    E=(S.bit_length()-1)+k
    cmp=lambda a,e: h*sign_cluster(terms+[(-h*a,e)])
    if cmp(1,E)<0:E-=1
    elif cmp(1,E+1)>=0:E+=1
    p=E-q+1
    lo=1<<(q-1)
    for t in range(q-2,-1,-1):
        cand=lo+(1<<t)
        if cmp(cand,p)>=0:lo=cand
    r=cmp(2*lo+1,p-1)
    if r>0 or (r==0 and lo%2):lo+=1
    if lo==2**q:lo//=2;p+=1
    return h*lo,p

for case in range(36):
    n=(2,3,5,7,9,11)[case%6]
    vpool=(0,1,-1,2,-2,8,2**70-4,2**70+9,-2**71,2**71)
    u=[[rng.choice(vpool) for k in range(n)] for i in range(n)]
    v=[[rng.choice(vpool) for j in range(n)] for k in range(n)]
    a=[[rng.randint(-300,280) for k in range(n)] for i in range(n)]
    b=[[rng.randint(-300,280) for j in range(n)] for k in range(n)]
    ex=[[u[i][k]+v[k][j] for i,j in product(range(n),repeat=2)] for k in range(n)]
    cut=[[rng.choice(ex[(i+j)%n])+rng.choice((0,-1,1)) for j in range(n)] for i in range(n)]
    m=(509,2**70+1,P127)[case%3]
    A=[[a[i][k]*pw(u[i][k],m)%m for k in range(n)] for i in range(n)]
    B=[[b[k][j]*pw(v[k][j],m)%m for j in range(n)] for k in range(n)]
    d=case%(n+1)+1
    cap=1+case%(n+3)
    for strict in (False,True):
        z=masked_by_pivots(u,v,A,B,cut,m,d,cap,strict)
        for i,j in product(range(n),repeat=2):
            c=cut[i][j]
            trm=[(a[i][k]*b[k][j],u[i][k]+v[k][j]) for k in range(n)]
            bias=(rng.randint(-130,190),rng.choice(vpool))
            scope=[(v,e) for v,e in trm+[bias] if e>c or (not strict and e==c)]
            mterm=(z[i][j]*pw(-c,m)+(bias[0]*pw(bias[1]-c,m) if bias[1]>c or (not strict and bias[1]==c) else 0))%m
            assert mterm==mod_scalar(scope,c,m)
            counts["batched_cut_modular_outputs"]+=1
            if (i+j+case+int(strict))%7==0:
                q=1+(i*3+j+case)%18
                assert round_suffix(trm+[bias],q)==round_independent(trm+[bias],q)
                counts["wide_matrix_exact_rounds"]+=1

tests=[]
Z=2**200+41
for g in (-Z,-1000,0,Z):
    for q in range(1,12):
        # Integer-rounding midpoints with respectively even and odd lower
        # coefficient, preceded by exact cancellation far above the answer.
        for M in (2**q+1, 2**(q+1)-1):
            for tail in (-1,0,1):
                tests.append(([(1,g+Z),(-2,g+Z-1),(M,g),(tail,g-Z)],q))
        tests.append(([(1,g+Z),(-2,g+Z-1)],q))
        tests.append(([(1,g),(-1,g-Z)],q))
        tests.append(([(1,g),(-1,g-1),(-1,g-2),(-1,g-2),(1,g-Z)],q))
for j in range(1024):
    p=1+j%17
    terms=[(rng.randint(-65536,65536),rng.randint(-290,291))
           for _ in range(rng.randint(1,24))]
    tests.append((terms,p))
for terms,q in tests:
    x=round_suffix(terms,q)
    ref=round_independent(terms,q)
    assert x==ref
    if max((e for c,e in terms),default=0)-min((e for c,e in terms),default=0)<5000:
        t=min(e for c,e in terms)
        z=sum(c<<(e-t) for c,e in terms)
        # Third independent short-span nearest-even implementation.
        if z:
            dg=abs(z)
            d=max(dg.bit_length()-q,0)
            r=dg>>d
            rem=dg%(2**d)
            if rem*2>(2**d) or (rem*2==2**d and r%2):r+=1
            if r==2**q:r//=2;d+=1
            change=q-r.bit_length()
            r<<=change
            assert x==(intsign(z)*r,t+d-change)
        else:
            assert x==(0,0)
        counts["dense_integer_oracle_overlaps"]+=1
    counts["signed_dyadic_scalar_rounds"]+=1
print(json.dumps(dict(counts),sort_keys=True,indent=2))
