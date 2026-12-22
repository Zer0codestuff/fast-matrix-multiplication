#!/usr/bin/env python3
"""For Borel-relaxed E111 spaces: image under regular Koszul normalization must commute and share traces."""
import json, random
from itertools import product,combinations
from collections import Counter
from F689_borel_pair_census import P
from F690_borel_triple_census import ambient
from F691_borel_mixed_join_census import rba,rca,rbc
def echelon(A):
    A=[list(a) for a in A]
    if not A:return A,[]
    piv=[];k=0
    for j in range(len(A[0])):
        h=next((i for i in range(k,len(A)) if A[i][j]%P),None)
        if h is None:continue
        A[k],A[h]=A[h],A[k]; inv=pow(int(A[k][j]),-1,P); A[k]=[x*inv%P for x in A[k]]
        for i in range(len(A)):
            if i==k:continue
            u=A[i][j]
            if u:A[i]=[(a-u*b)%P for a,b in zip(A[i],A[k])]
        piv.append(j);k+=1
        if k==len(A):break
    return A[:k],piv
def inverse(A):
    n=len(A)
    v,p=echelon([list(a)+[int(i==j) for j in range(n)] for i,a in enumerate(A)])
    assert p==list(range(n));return [a[n:] for a in v]
def nullspace(A,n):
    R,p=echelon(A)
    ans=[]
    for j in range(n):
        if j in p:continue
        v=[0]*n;v[j]=1
        for a,k in zip(R,p):v[k]=-a[j]%P
        ans.append(v)
    return ans
def lift(t,pro):
    e=list(product(range(4),range(2*t),range(2*t)))
    u={x:i for i,x in enumerate(e)};z=len(e);pa=list(range(z+1));siz=[1]*(z+1)
    def find(i):
        while i!=pa[i]:pa[i]=pa[pa[i]];i=pa[i]
        return i
    def merge(i,j):
        i,j=find(i),find(j)
        if i!=j:
            if siz[i]<siz[j]:i,j=j,i
            pa[j]=i;siz[i]+=siz[j]
    for (i,j),rows in zip(((0,1),(0,2),(1,2)),pro):
        k=3-i-j
        for r in rows:
            for a in range((4,2*t,2*t)[k]):
                q=[]
                for b,c in r:
                    l=[0]*3;l[i],l[j],l[k]=b,c,a;q.append(u[tuple(l)])
                merge(q[0],q[1] if len(q)==2 else z)
    groups={}
    for i,a in enumerate(e):
        v=find(i)
        if v!=find(z):groups.setdefault(v,[]).append(a)
    return list(groups.values())
def kmap(t,s,ell):
    i=next(i for i in range(4) if ell[i]);ns=[j for j in range(4) if j!=i]
    A=[]
    for j in range(4):
        A.append([int(j==h) if j!=i else -ell[h]*pow(ell[i],-1,P)%P for h in ns])
    n=6*t;out=[[0]*n for _ in range(n)];pairs=((0,1),(0,2),(1,2))
    for a,b,c in s:
        for j,(u,v) in enumerate(pairs):
            out[3*c+j][3*b+v]=(out[3*c+j][3*b+v]+A[a][u])%P
            out[3*c+j][3*b+u]=(out[3*c+j][3*b+u]-A[a][v])%P
    return out
def mul(A,B):
    C=list(zip(*B))
    return [[sum(a*b for a,b in zip(r,c))%P for c in C] for r in A]
def tr(A):return sum(r[i] for i,r in enumerate(A))%P
def comb(xs,co):
    n=len(xs[0]); nz=[(x,c) for x,c in zip(xs,co) if c]
    return [[sum(c*x[i][j] for x,c in nz)%P for j in range(n)] for i in range(n)]
def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json')); camp=xs['candidates']; amb,es=ambient(t)
    rr=3*t;target=[(2*i+j,t*j+w,t*i+w) for i,j,w in product(range(2),range(2),range(t))]
    ells=[(1,0,0,1),(1,1,1,2),(0,1,1,1),(1,-1,2,1),(2,0,0,1),(1,0,1,1),(1,1,0,1)]
    invs=[inverse(kmap(t,target,h)) for h in ells]
    rng=random.Random(40821)
    hist=Counter();survs=[];logs=[]
    for i,j,k,dim,path in xs['survivors']:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es));basis=lift(t,pro);assert len(basis)==dim
        assert all(not(set(g)&set(target)) or set(g)<=set(target) for g in basis) and set(target)<=set(i for g in basis for i in g)
        mats=[[mul(kmap(t,v,h),I) for v in basis] for h,I in zip(ells,invs)]
        trs=[[tr(A) for A in b] for b in mats]
        N=nullspace([[(a-b)%P for a,b in zip(z,trs[0])] for z in trs[1:]],len(basis))
        D=len(N)
        if D<rr:hist['trace']+=1;logs.append((i,j,k,dim,D,'trace'));continue
        mats=[[comb(as0,v) for v in N] for as0 in mats]
        maxrank=0
        forms=[]
        for MMM in mats:
            cc={}
            for a,b in combinations(range(D),2):
                U,V=mul(MMM[a],MMM[b]),mul(MMM[b],MMM[a])
                cc[a,b]=[(x-y)%P for u,v in zip(U,V) for x,y in zip(u,v)]
            # exact row basis of span of coordinate linear forms; fast RREF only if many duplicates.
            # use deterministic random coefficient matrices as certificates first; append all unique forms.
            n=len(MMM[0])
            sample=[[cc[a,b][p] for a,b in combinations(range(D),2)] for p in range(n*n)]
            forms.extend(set(tuple(x) for x in sample if any(x)))
        forms,_=echelon(forms)
        if forms:
            for it in range(20):
                co=[rng.randrange(P) for z in forms];v=[sum(c*x for c,x in zip(co,jj))%P for jj in zip(*forms)]
                M=[[0]*D for _ in range(D)]
                for (a,b),m in zip(combinations(range(D),2),v):M[a][b]=m;M[b][a]=-m%P
                maxrank=max(maxrank,len(echelon(M)[1]))
        if D-maxrank//2<rr:hist['comm']+=1;logs.append((i,j,k,dim,D,'comm',maxrank));continue
        hist['survive']+=1;survs.append((i,j,k,dim,D,maxrank,len(forms),path))
    print(json.dumps({'t':t,'hist':hist,'logs':logs,'survivors':survs},indent=2))
if __name__=='__main__':main(4)
