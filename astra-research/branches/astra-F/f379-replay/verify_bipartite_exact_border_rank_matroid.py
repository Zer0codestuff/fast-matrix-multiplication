from itertools import product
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
def cut(M,a,b,p):
    R=[];fullx=(1<<a)-1;fully=(1<<b)-1
    for x in range(1<<a):
        I=[i for i in range(a)if x>>i&1]
        R.append([rank([[M[i][j] for j in range(b)if y>>j&1]for i in I],p)for y in range(1<<b)])
    mx=max(R[x][y]+R[fullx^x][fully^y]for x in range(1<<a)for y in range(1<<b))
    mn=min(a+b-x.bit_count()-y.bit_count()+2*R[x][y]for x in range(1<<a)for y in range(1<<b))
    return mx,mn
cases=0
for p,shapes in ((2,((1,5),(2,5),(3,3),(3,4))),(3,((2,3),(3,2))),(5,((2,2),))):
    for a,b in shapes:
        for x in product(range(p),repeat=a*b):
            M=[x[i:i+b]for i in range(0,a*b,b)]
            z,y=cut(M,a,b,p)
            assert z==y
            cases+=1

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
def thicken(P,Q,r,na,nb,U,edges,q,p):
    m=na+nb;d=2*r*q
    unit={0:{0:1}}
    Z={0:{0:1},q+1:{2:1}}
    terms=[]
    if p!=2:
        inv2=pow(2,-1,p)
        for b in range(r):
            for i in range(1,q+1):
                L=[{0:{0:1},i:{1:P[v][b]}} for v in range(na)]
                plus=L+[{0:{0:1},i:{1:Q[v][b]}} for v in range(nb)]
                minus=L+[{0:{0:1},i:{1:-Q[v][b]}} for v in range(nb)]
                terms.extend((({-2:inv2},plus),({-2:-inv2},minus)))
        def cf(v,sign,z):
            scale=inv2*(int(v in U)+(sum(Q[v-na]) if v>=na else 0))*sign%p
            return {0:{0:1},**{i:{1:scale}for i in range(1,q+1)},**({q+1:{2:1}}if z else {})}
        terms.extend((({-2:1},[cf(v,-1,True)for v in range(m)]),({-2:-1},[cf(v,1,False)for v in range(m)])))
    elif d:
        B=lambda x,y:(sum(a*b for a,b in zip(x,y))+sum(x)*sum(y))%2
        V=[[int(i==j) for j in range(d)] for i in range(d)]
        basis=[]
        while V:
            u=V.pop(); k=next(k for k,v in enumerate(V) if B(u,v))
            v=V.pop(k);basis.extend((u,v))
            V=[[(z+B(v,x)*a+B(u,x)*b)%2 for z,a,b in zip(x,u,v)]for x in V]
        ps=[[0]*d]+[[int(i==j)for j in range(d)]for i in range(d)]+[[1]*d]
        ps=[[sum(a*b for a,b in zip(x,v))%2 for v in basis]for x in ps]
        for i,x in enumerate(ps):
            L=[]
            for l in range(m):
                w=P[l] if l<na else Q[l-na]
                a=[sum(w[b]*x[2*(r*j+b)+int(l>=na)]for b in range(r))%2 for j in range(q)]
                row={0:{0:1},**{j+1:{1:z} for j,z in enumerate(a)if z}}
                if i==0:row[q+1]={2:1}
                L.append(row)
            terms.append(({-2:1},L))
        for v in U:
            for j in range(1,q+1):terms[0][1][v][j]={1:1}
    else:
        K0=[{0:{0:1},**({j:{1:1}for j in range(1,q+1)} if v in U else {})}for v in range(m)]
        terms=[({-2:1},[Z]*m),({-2:1},K0)]
    for v in U:
        for i in range(1,q+1):
            L=[]
            for u in range(m):
                if u==v:L.append({i:{0:1}})
                else:
                    extra=int(p==2 and u in U and u>v)
                    L.append({0:{0:1},**{j:{1:extra+edges.get((v,u),0)*int(i==j)}for j in range(1,q+1)}})
            terms.append(({-1:1},L))
    return terms

cf=0;cfset=0
for q,na,nb,U,P,Q in (
    (1,2,2,{0,1},[[],[]],[[],[]]),
    (2,2,2,{0,1},[[],[]],[[],[]]),
    (1,2,3,set(),[[1],[1]],[[1],[1],[1]]),
    (2,2,2,set(),[[1],[1]],[[1],[1]]),
    (1,3,4,{0},[[0],[1],[1]],[[1],[1],[0],[0]]),
    (1,2,2,set(),[[1,0],[0,1]],[[1,0],[1,1]]),
):
    r=len(P[0]);m=na+nb
    for p in (2,3,5,7):
        rem={(i,j+na):sum(a*b for a,b in zip(P[i],Q[j]))%p for i in range(na)for j in range(nb)}
        stars={(v,j):1 for v in U for j in range(na,m)if (na!=3 or j>=na+2)}
        T=thicken(P,Q,r,na,nb,U,stars,q,p)
        assert len(T)==q*(2*r+len(U))+2
        for I in product(range(q+2),repeat=m):
            C=evalrank(T,I,p)
            inds=[i for i,v in enumerate(I)if v]
            exp=0
            if len(inds)==1 and I[inds[0]]==q+1:exp=1
            if len(inds)==2 and I[inds[0]]==I[inds[1]]<=q:
                t=tuple(inds);exp=(rem.get(t,0)+stars.get(t,0))%p
            assert not any(i<0 and a%p for i,a in C.items()) and C.get(0,0)%p==exp
            cf+=1
        cfset+=1

ranks=[]
for k in range(2,8):
    n=(1<<k)-1
    M=[[ (x&y).bit_count()%2 for y in range(1,n+1)]for x in range(1,n+1)]
    for p in (2,3,5):
        h=rank(M,p); assert h==(k if p==2 else n)
    ranks.append((k,n))
res=dict(status='PASS',matroid_rank_fixtures=cases,combined_exact_tapes=cfset,exact_coeffs=cf,parity_matrix_ranks=ranks)
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
