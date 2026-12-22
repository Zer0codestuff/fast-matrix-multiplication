from itertools import product, combinations
from collections import deque
from math import comb
from pathlib import Path
import json

def rref(A,p):
    X=[[int(z)%p for z in row] for row in A];n=len(X);r=0;inds=[]
    if not X:return X,inds
    cols=len(X[0])
    for j in range(cols):
        i=next((i for i in range(r,n) if X[i][j]),None)
        if i is None:continue
        X[i],X[r]=X[r],X[i];d=pow(X[r][j],-1,p);X[r]=[d*z%p for z in X[r]]
        for k in range(n):
            if k!=r and X[k][j]:
                u=X[k][j];X[k]=[(x-u*y)%p for x,y in zip(X[k],X[r])]
        inds.append(j);r+=1
        if r==n:break
    return X[:r],inds
def rank(A,p):return len(rref(A,p)[1])

def field(p,e,poly):
    q=p**e
    V=[[(i//(p**j))%p for j in range(e)] for i in range(q)]
    A=[[sum(((x+y)%p)*p**j for j,(x,y) in enumerate(zip(u,v))) for v in V] for u in V]
    M=[]
    for u in V:
        row=[]
        for v in V:
            z=[0]*(2*e-1)
            for i,j in product(range(e),repeat=2):z[i+j]+=u[i]*v[j]
            for i in range(2*e-2,e-1,-1):
                k=z[i]%p
                for j in range(e): z[i-e+j]-=k*poly[j]
            row.append(sum((z[j]%p)*p**j for j in range(e)))
        M.append(row)
    for x in range(1,q):assert M[x].count(1)==1 and len(set(M[x]))==q
    return V,A,M

def points_nonzero_matrix(p,e,poly,g):
    q=p**e;_,add,mul=field(p,e,poly)
    labels=[]
    for j in range(g):
        for tail in product(range(q),repeat=g-j-1):labels.append((0,)*j+(1,)+tail)
    def nz(x,y):
        v=0
        for a,b in zip(x,y):v=add[v][mul[a][b]]
        return int(v!=0)
    return [[nz(x,y) for y in labels] for x in labels]

def partition(M,p,d):
    N=len(M);k=(N+d-1)//d
    rk,piv=rref(M,p); assert len(piv)==d
    rows=[[row[i] for i in piv] for row in M]
    def indep(S):return rank([rows[e] for e in S],p)==len(S)
    colors=[[] for _ in range(k)]
    exchanges=0
    for root in range(N):
        Q=deque([root]);seen={root:None};end=None
        while Q and end is None:
            e=Q.popleft()
            for col,S in enumerate(colors):
                if e in S:continue
                if indep(S+[e]):
                    end=(e,col);break
                for y in S:
                    if y in seen:continue
                    Z=[e if z==y else z for z in S]
                    if indep(Z):seen[y]=(e,col);Q.append(y)
        assert end is not None
        e,j=end;colors[j].append(e)
        while e!=root:
            prev,col=seen[e];colors[col].remove(e);colors[col].append(prev);exchanges+=1;e=prev
        assert all(indep(S) for S in colors)
        assert sorted(sum(colors,[]))==list(range(root+1))
    for j,S in enumerate(colors):
        for x in range(N):
            if len(S)==d:break
            if x not in S and indep(S+[x]):S.append(x)
        assert len(S)==d
    assert len(set(sum(colors,[])))==N and all(len(S)==d for S in colors)
    return colors,exchanges

def byblock(components):
    n=sum(map(len,components)); out=[[0]*n for _ in range(n)];i=0
    for B in components:
        for j,r in enumerate(B):out[i+j][i:i+len(B)]=r
        i+=len(B)
    return out

def analytic_prime(seed,p):
    # A parity-controlled constant DAG, enough to certify the compressed explicit option.
    n=1;ed=[];prev=0
    for bit in bin(seed)[3:]:
        a,b=n,n+1;n+=2
        if bit=='1':z=n;n+=1
        v=n;n+=1
        ed.extend([(v,a),(v,b),(a,prev),(b,prev)])
        if bit=='1':ed.extend([(v,z),(z,0)])
        prev=v
    U=[[int(i==j) for j in range(n)] for i in range(n)]
    for i,j in ed:U[i][j]=1
    invcol=[0]*n;invcol[0]=1
    for i in range(1,n):invcol[i]=-sum(U[i][j]*invcol[j] for j in range(i))
    assert invcol[prev]==seed
    R=[[0]*(2*n+1) for _ in range(2*n+1)]
    for i,j in product(range(n),repeat=2):R[i][n+j]=R[n+j][i]=U[i][j]
    R[0][-1]=R[-1][0]=R[n+prev][-1]=R[-1][n+prev]=1
    R[-1][-1]=int(p!=2)
    assert R[-1][-1]-2*seed==-p
    return R

case=[]; exch=0; minors=0; overlaps=0
for p,e,poly,maxg in [(2,1,(0,),6),(3,1,(0,),4),(5,1,(0,),3),(7,1,(0,),3),
                       (2,2,(1,1),3),(2,3,(1,1,0),3),(3,2,(1,0),3)]:
    q=p**e
    for g in range(2,maxg+1):
        M=points_nonzero_matrix(p,e,poly,g);N=len(M);d=comb(g+p-2,p-1)**e
        assert N==(q**g-1)//(q-1) and rank(M,p)==d
        for i,j in product(range(N),repeat=2):
            assert sum(x*y for x,y in zip(M[i],M[j]))==q**(g-2)*(int(i==j)+q-1)
            overlaps+=1
        S,k=partition(M,p,d);exch+=k
        for I,J in product(S,repeat=2):
            assert rank([[M[i][j] for j in J]for i in I],p)==d
            minors+=1
        # Both sets of physical occurrences really select every label and yield the original matrix.
        occ=sum(S,[]);slots=[occ.index(i) for i in range(N)]
        assert [[M[occ[i]][occ[j]] for j in slots] for i in slots]==M
        for small in (2,3,5,7,11,13):
            assert rank(M,small)==(d if small==p else N);minors+=1
        case.append(dict(q=q,g=g,N=N,d=d,sites_per_side=len(S)))

primes=[2,3,5,7,11,13,17,19,23,29,101,103,127,1009,65537]
for p in primes:
    c=1 if p==2 else (p+1)//2
    R=analytic_prime(c,p);N=len(R)
    for l in sorted(set(primes+[p])):
        assert rank(R,l)==N-int(p==l)
for profile in ({2:2,3:1,5:4},{3:2,13:2},{7:3,17:1,19:1},{2:5}):
    B=byblock([[[int(i!=j)for j in range(p+1)]for i in range(p+1)]for p,m in profile.items()for _ in range(m)])
    for p in primes:
        assert rank(B,p)==len(B)-profile.get(p,0)
r=dict(status='PASS',basis_partition_exchanges=exch,exact_pair_gram_and_field_rank_fixtures=minors,integer_overlap_coefficients=overlaps,projective_cases=case,compact_symmetric_prime_fixtures=len(primes),programmed_drop_profiles=4)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

