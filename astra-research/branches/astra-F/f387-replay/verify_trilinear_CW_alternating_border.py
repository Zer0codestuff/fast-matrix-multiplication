from itertools import product, combinations
from pathlib import Path
import random,json

P=2
rnd=random.Random(387)
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))%P
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def rr(A,n):
    X=[[int(z)%P for z in row] for row in A]; assert all(len(row)==n for row in X)
    Q=[];r=0
    for j in range(n):
        k=next((k for k in range(r,len(X)) if X[k][j]),None)
        if k is None:continue
        X[r],X[k]=X[k],X[r]
        t=pow(X[r][j],-1,P);X[r]=[t*z%P for z in X[r]]
        for k in range(len(X)):
            if k!=r and X[k][j]:
                t=X[k][j];X[k]=[(a-t*b)%P for a,b in zip(X[k],X[r])]
        Q.append(j);r+=1
    return X[:r],Q
def null(A,n):
    X,Q=rr(A,n);out=[]
    for j in range(n):
        if j in Q:continue
        z=eye(n)[j]
        for x,i in zip(X,Q):z[i]=-x[j]%P
        out.append(z)
    return out
def mulrows(c,A,n):return [sum(x*row[j] for x,row in zip(c,A))%P for j in range(n)]
def bil(x,M,y):return dot(x,[dot(row,y) for row in M])
def tr(A,n):return [[x[i] for x in A] for i in range(n)]
def inv(A):
    n=len(A)
    X,Q=rr([r+e for r,e in zip(A,eye(n))],2*n);assert Q==list(range(n));return [r[n:] for r in X]
def app(A,B,na,nb,nc):
    return [[dot(row,col) for col in tr(B,nc)] for row in A]
def extend(A,B,n): # append basis of B extending A
    R=list(A);added=[]
    for b in B:
        if len(rr(R+[b],n)[0])>len(R):R.append(b);added.append(b)
    return added
def skew(w,blocks,alternating=True):
    starts=[0,w[0],w[0]+w[1]];X=[[0]*sum(w) for _ in range(sum(w))]
    for (i,j),M in blocks.items():
        s=-1 if (i,j)==(0,2) and alternating else 1
        for a,b in product(range(w[i]),range(w[j])):
            X[starts[i]+a][starts[j]+b]=s*M[a][b]%P
            X[starts[j]+b][starts[i]+a]=(-s if alternating else s)*M[a][b]%P
    return X
def omega(x,y,d):return (dot(x[:d],y[d:])-dot(x[d:],y[:d]))%P
def construct(abc,d,AB,AC,BC):
    # Input BC has an active identity block and arbitrary radical dimensions.
    a,b,c=abc
    D=[x[d:]+y[d:] for x,y in zip(AB,AC)]
    A0=null(tr(D,b+c-2*d),a)
    m=a-len(A0)
    pairs0=[mulrows(x,AB,b)[:d]+mulrows(x,AC,c)[:d] for x in A0]
    W=[[omega(x,y,d) for y in pairs0] for x in pairs0]
    k=len(A0);s=len(rr(W,k)[0])//2
    # Greedy isotropic basis in the restricted A-domain (includes the radical).
    I=[]
    for _ in range(k-s):
        O=null([[dot(row,v) for row in W] for v in I],k)
        add=extend(I,O,k);assert add;I.append(add[0])
    A=[mulrows(x,A0,a) for x in I]
    H0=[mulrows(x,AB,b)[:d]+mulrows(x,AC,c)[:d] for x in A]
    L=rr(H0,2*d)[0]
    while len(L)<d:
        R=null([[-z%P for z in x[d:]]+x[:d] for x in L],2*d)
        L+=extend(L,R,2*d)[:1]
    hL=[x[:d] for x in L]; vL=[x[d:] for x in L]
    H=[mulrows(z,hL,d) for z in null(tr(vL,d),d)]
    V=[mulrows(z,vL,d) for z in null(tr(hL,d),d)]
    h,v=len(H),len(V)
    U=extend(V,null(H,d),d)
    UH=extend(V+U,eye(d),d)
    assert len(UH)==h
    rows=UH+V+U;dual=tr(inv(rows),d)
    pU=[[dot(x[:d],u) for u in U] for x in L]
    qU=[[dot(x[d:],u) for u in dual[h+v:]] for x in L]
    u=len(U)
    _,piv=rr(tr(pU,u),d)
    Hmat=app(inv([pU[i] for i in piv]),[qU[i] for i in piv],u,u,u)
    assert Hmat==tr(Hmat,u) and app(pU,Hmat,d,u,u)==qU
    moment=inv(Hmat)
    B=[x+[0]*(b-d) for x in rows[h:]]+eye(b)[d:]
    C=[x+[0]*(c-d) for x in dual[:h]+dual[h+v:]]+eye(c)[d:]
    profiles=[
        [mulrows([dot(mulrows(x,AB,b)[:d],w) for w in U],Hmat,u) for x in A],
        [[0]*u for _ in range(v)]+eye(u)+[[0]*u for _ in range(b-d)],
        [[0]*u for _ in range(h)]+Hmat+[[0]*u for _ in range(c-d)]
    ]
    blocks={(0,1):AB,(0,2):AC,(1,2):BC};choices=[A,B,C]
    for (i,j),M in blocks.items():
        for x,y,fx,fy in ((x,y,fx,fy) for x,fx in zip(choices[i],profiles[i]) for y,fy in zip(choices[j],profiles[j])):
            assert bil(x,M,y)==bil(fx,moment,fy)
    assert sum(abc)-sum(map(len,choices))+u==d+m+s
    return m,s,choices,profiles,moment

def lin(A,B):
    C=A.copy()
    for i,b in B.items():
        C[i]=(C.get(i,0)+b)%P
        if C[i]==0:C.pop(i)
    return C
def mp(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():C=lin(C,{i+j:a*b})
    return C
def pf(X,Q):
    # diagonalize or build symplectic basis; char2 nonalt diagonalization
    n=len(Q); V=eye(n); B=[]; diag=[]
    while V:
        cand=next((v for v in V if bil(v,Q,v)),None)
        if cand is None and P!=2:
            cand=next(([(a+b)%P for a,b in zip(v,w)] for v,w in combinations(V,2) if bil(v,Q,w)),None)
        if cand is not None:
            U=extend([cand],V,n);di=bil(cand,Q,cand);B.append(cand);diag.append(di)
            V=[[(a-bil(w,Q,cand)*pow(di,-1,P)*b)%P for a,b in zip(w,cand)] for w in U]
            continue
        assert P==2 and len(V)%2==0
        alt=[]
        while V:
            u=V.pop(); k=next(k for k,v in enumerate(V) if bil(u,Q,v));v=V.pop(k)
            alt.extend((u,v))
            V=[[(x+bil(w,Q,v)*a+bil(w,Q,u)*b)%2 for x,a,b in zip(w,u,v)] for w in V]
        if B:
            for u,v in zip(alt[::2],alt[1::2]):
                w=B.pop(); B.extend([[(a+b)%2 for a,b in zip(w,u)],[(a+b)%2 for a,b in zip(w,v)],[(a+b+c)%2 for a,b,c in zip(w,u,v)]])
                diag.extend([1,1])
        else:B=alt
    coord=[mulrows(x,inv(B),n) for x in X]
    return coord,diag

def tape(abc,blocks,choice,profiles,moment):
    # Work in survivor bases, extend to full bases to get literal deleted atoms.
    full=[x+extend(x,eye(n),n) for x,n in zip(choice,abc)]
    d=len(moment); n0=sum(map(len,choice))
    if d:
        F,diag=pf(sum(profiles,[]),moment)
    else:F=[[] for _ in range(n0)];diag=[]
    fixed={}
    k=0
    for i,L in enumerate(choice):
        for j in range(len(L)): fixed[i,j+1]=F[k];k+=1
    dels=[(i,j+1) for i in range(3) for j in range(len(choice[i]),abc[i])]
    G={};S={}
    for (i,j),M in blocks.items():
        for x,y in product(range(abc[i]),range(abc[j])):
            g=bil(full[i][x],M,full[j][y]);a,b=(i,x+1),(j,y+1)
            G[a,b]=g
            if a in dels:S[a,b]=g
            elif b in dels:S[b,a]=g
    def box():return [{0:{0:1}} for _ in abc]
    T=[]
    if diag:
        for i,k in enumerate(diag):
            L=box()
            for (v,j),f in fixed.items():L[v][j]={1:f[i]}
            T.append(({-2:k},L))
        ss=sum(diag)%P;L=box()
        for (v,j),f in fixed.items():L[v][j]={2:dot(f,diag)}
        T.append(({-3:-1},L));L=box()
        for v,n in enumerate(abc):L[v][n+1]={3:1}
        for v,j in dels:L[v][j]={2:-1,3:-ss}
        T.append(({-3:1,-2:-ss},L))
    elif d:
        assert P==2 and d%2==0
        pts=[[0]*d]+eye(d)+[[1]*d]
        J=lambda a,b:(dot(a,b)+sum(a)*sum(b))%2
        V=eye(d);E=[]
        while V:
            x=V.pop();k=next(k for k,y in enumerate(V)if J(x,y));y=V.pop(k);E.extend((x,y))
            V=[[(w+J(v,y)*a+J(v,x)*b)%2 for w,a,b in zip(v,x,y)] for v in V]
        for h,x in enumerate(pts):
            L=box()
            for (v,j),f in fixed.items():L[v][j]={1:dot([dot(x,z) for z in E],f)}
            if h==0:
                for v,n in enumerate(abc):L[v][n+1]={2:1}
                for v,j in dels:L[v][j]={1:1}
            T.append(({-2:1},L))
    else:
        L=box();L2=box()
        for v,n in enumerate(abc):L[v][n+1]={2:1}
        for v,j in dels:L2[v][j]={1:1}
        T=[({-2:1},L),({-2:-1},L2)]
    if not diag:
        for a,b in combinations(dels,2):
            if a[0]!=b[0]:S[a,b]=(S.get((a,b),0)+1)%P
    for v,j in dels:
        L=box();L[v]={j:{0:1}}
        for u,i in product(range(3),range(1,max(abc)+1)):
            if u!=v and i<=abc[u]:L[u][i]={1:S.get(((v,j),(u,i)),0)}
        T.append(({-1:1},L))
    assert len(T)==d+len(dels)+2
    checks=0
    for idx in product(*(range(n+2) for n in abc)):
        sup=[(i,j) for i,j in enumerate(idx) if j];want=0
        if len(sup)==1 and sup[0][1]==abc[sup[0][0]]+1:want=1
        if len(sup)==2:want=G.get(tuple(sup),0)
        got={}
        for wr,L in T:
            u=wr
            for z,row in zip(idx,L):
                u=mp(u,row.get(z,{}))
                if not u:break
            got=lin(got,u)
        assert not any(i<0 and z for i,z in got.items()) and got.get(0,0)%P==want
        checks+=1
    return checks

counts=dict(constructive_fixtures=0,exact_coefficients=0,atom_fixtures=0,literal_gap_fixtures=0,permutations=0,field_list=[2,3,5,7])
for P in counts['field_list']:
    for a,b,c in product(range(4),repeat=3):
        for d in range(min(b,c)+1):
            AB=[[rnd.randrange(P) for _ in range(b)] for _ in range(a)]
            AC=[[rnd.randrange(P) for _ in range(c)] for _ in range(a)]
            BC=[[int(i==j and i<d) for j in range(c)] for i in range(b)]
            abc=(a,b,c);blocks={(0,1):AB,(0,2):AC,(1,2):BC}
            m,s,V,F,H=construct(abc,d,AB,AC,BC)
            A=skew(abc,blocks)
            assert len(rr(A,sum(abc))[0])==2*(d+m+s)
            for x in ((1,2,0),(2,0,1),(1,0,2)):
                old=[0,a,a+b];pi=[old[j]+i for j in x for i in range(abc[j])]
                X=[[A[i][j] for j in pi] for i in pi];assert len(rr(X,sum(abc))[0])==2*(d+m+s);counts['permutations']+=1
            counts['exact_coefficients']+=tape(abc,blocks,V,F,H)
            counts['constructive_fixtures']+=1
    A=(3,4,3)
    for _ in range(100):
        a,b,c=([rnd.randrange(P) for _ in range(d)] for d in A)
        B={(0,1):[[x*y*c[0] for y in b]for x in a],(0,2):[[x*y*b[0] for y in c]for x in a],(1,2):[[x*y*a[0] for y in c]for x in b]}
        assert len(rr(skew(A,B),sum(A))[0])<=2;counts['atom_fixtures']+=1
    for w in range(2,26,2):
        PP,QQ=[[1,1],[1,0]],[[0,1],[1,1]]
        AB=[[PP[i%2][j%2] if i//2==j//2 else 0 for j in range(w)] for i in range(w)]
        AC=[[QQ[i%2][j%2] if i//2==j//2 else 0 for j in range(w)] for i in range(w)]
        B={(0,1):AB,(0,2):AC,(1,2):eye(w)}
        a=skew((w,w,w),B);assert len(rr(a,3*w)[0])==(2*w if P==2 else 3*w)
        assert len(rr(AB,w)[0])==len(rr(AC,w)[0])==w
        counts['literal_gap_fixtures']+=1
r=dict(status='PASS',**counts)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))

