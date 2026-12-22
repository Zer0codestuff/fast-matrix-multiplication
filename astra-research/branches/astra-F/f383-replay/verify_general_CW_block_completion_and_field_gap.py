from itertools import product,combinations
from pathlib import Path
import json

def rank(Z,p):
    A=[list(b) for b in Z]
    if not A:return 0
    n=len(A);r=0
    for j in range(len(A[0])):
        z=next((i for i in range(r,n)if A[i][j]%p),None)
        if z is None:continue
        A[z],A[r]=A[r],A[z]
        u=pow(A[r][j],-1,p)
        A[r]=[a*u%p for a in A[r]]
        for k in range(r+1,n):
            u=A[k][j]
            A[k]=[(a-u*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==n:break
    return r
def add(A,B,p):
    C=A.copy()
    for i,b in B.items():
        z=(C.get(i,0)+b)%p
        if z:C[i]=z
        else:C.pop(i,None)
    return C
def mp(A,B,p):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            C=add(C,{i+j:a*b},p)
    return C
def evalrank(terms,I,p):
    C={}
    for a,L in terms:
        x=a
        for row,i in zip(L,I):
            x=mp(x,row.get(i,{}),p)
            if not x:break
        C=add(C,x,p)
    return C

def instance(p,w,delset,dim):
    m=len(w)
    T=sorted(delset)
    sym=lambda x,y:sum(x[j]*(y[j^1] if p==2 else (j+1)*y[j])for j in range(dim))%p
    prof={(v,i):[0]*dim if (v,i)in delset else [int((v+2*i)%dim==j)+(v+i+j)%p for j in range(dim)]
          for v in range(m)for i in range(1,w[v]+1)}
    G={};S={}
    for v,u in combinations(range(m),2):
        for i,j in product(range(1,w[v]+1),range(1,w[u]+1)):
            a,b=(v,i),(u,j)
            if a in delset or b in delset:
                x=(v+u+i+2*j)%p
                if a in delset:S[a,b]=x
                else:S[b,a]=x
                G[a,b]=x
            else:
                x=sym(prof[a],prof[b]);G[a,b]=x
    if dim and p!=2:
        ss=sum(range(1,dim+1))%p
        terms=[({-2:j+1},[{0:{0:1},**{i:{1:prof[v,i][j]} for i in range(1,w[v]+1)}}for v in range(m)])for j in range(dim)]
        terms.append(({-3:-1},[{0:{0:1},**{i:{2:sum((j+1)*prof[v,i][j]for j in range(dim))}for i in range(1,w[v]+1)}}for v in range(m)]))
        terms.append(({-3:1,-2:-ss},[{0:{0:1},w[v]+1:{3:1},**{i:{2:-1,3:-ss}for u,i in T if u==v}}for v in range(m)]))
    elif dim:
        J=lambda x,y:(sum(a*b for a,b in zip(x,y))+sum(x)*sum(y))%2
        V=[[int(i==j)for j in range(dim)]for i in range(dim)];basis=[]
        while V:
            u=V.pop();k=next(k for k,v in enumerate(V)if J(u,v));v=V.pop(k)
            basis.extend((u,v))
            V=[[(z+J(v,x)*a+J(u,x)*b)%2 for z,a,b in zip(x,u,v)]for x in V]
        pts0=[[0]*dim]+[[int(i==j) for j in range(dim)]for i in range(dim)]+[[1]*dim]
        pts=[[sum(a*b for a,b in zip(x,y))%2 for y in basis]for x in pts0]
        terms=[]
        for j,x in enumerate(pts):
            terms.append(({-2:1},[{0:{0:1},**{i:{1:sum(a*b for a,b in zip(x,prof[v,i]))%2}for i in range(1,w[v]+1)},
                                    **({w[v]+1:{2:1}}if j==0 else {})}for v in range(m)]))
        for v,i in T:terms[0][1][v][i]={1:1}
    else:
        terms=[({-2:1},[{0:{0:1},w[v]+1:{2:1}}for v in range(m)]),
               ({-2:-1},[{0:{0:1},**{i:{1:1}for v0,i in T if v==v0}}for v in range(m)])]
    adjust = (p==2 or dim==0)
    if adjust:
        # Negative extra edge of the altered affine anchor; when dim=0 its
        # coefficient is -1 and the tweak is +1; else char2 is used.
        for a,b in combinations(T,2):
            if a[0]!=b[0]:S[a,b]=(S.get((a,b),0)+1)%p
    for v,i in T:
        rows=[{i:{0:1}}if u==v else {0:{0:1},**{j:{1:S.get(((v,i),(u,j)),0)}for j in range(1,w[u]+1)}}
              for u in range(m)]
        terms.append(({-1:1},rows))
    assert len(terms)==dim+2+len(T)
    count=0
    for I in product(*[range(a+2)for a in w]):
        nz=[v for v in range(m)if I[v]]
        want=0
        if len(nz)==1 and I[nz[0]]==w[nz[0]]+1:want=1
        if len(nz)==2 and all(0<I[v]<=w[v]for v in nz):
            v,u=nz;want=G[(v,I[v]),(u,I[u])]
        C=evalrank(terms,I,p)
        assert not any(i<0 and a%p for i,a in C.items()) and C.get(0,0)%p==want
        count+=1
    return count

tapes=0;entry=0
for p in (2,3,5,7):
    for w,T,d in (((1,2,2,1),{(0,1),(2,2)},2),((3,1,1),{(0,1),(1,1)},4),
                    ((2,1,2),{(0,2),(2,2)},0),((1,1,1,1),set(),2),
                    ((2,2,2),{(0,2),(1,2),(2,2)},2)):
        entry+=instance(p,w,T,d);tapes+=1

gap=[]
for p in (3,5,7):
    t=pow(4,-1,p)
    M=[[0 if i==j else int(i%3==j%3)if (i<3)!=(j<3) else 1 if i<3 else t for j in range(6)]for i in range(6)]
    best=10;num=0
    for mask in range(64):
        A=[i for i in range(6)if mask>>i&1]
        for x in product(range(p),repeat=len(A)):
            X=[[x[i] if i==j else M[a][b]for j,b in enumerate(A)]for i,a in enumerate(A)]
            best=min(best,6-len(A)+rank(X,p));num+=1
    assert best==(3 if p==7 else 4)
    gap.append({'p':p,'diagonal_and_subset_cases':num,'border':best+2})
r=dict(status='PASS',combined_partial_block_tape_fixtures=tapes,exact_coefficient_checks=entry,completion_gap_prime_replays=gap)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
