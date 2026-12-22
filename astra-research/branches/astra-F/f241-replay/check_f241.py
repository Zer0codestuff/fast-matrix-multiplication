#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f237-replay'/'check_f237.py'
prefix=src.read_text().split('def one(')[0]
exec(compile(prefix,str(src),'exec'))
def cn(A,B):return [[a*b for a in aa for b in bb] for aa in A for bb in B]
def kv(a,b):return [x*y for x in a for y in b]
def colmat(vs):return list(map(list,zip(*vs)))
def flat(A):return [v for a in A for v in a]
def madd(A,B,t):return ([[x+t*y for x,y in zip(a,b)] for a,b in zip(A,B)])
def zero(n,m):return [[Q(0)]*m for _ in range(n)]
def fromflat(v,n):return [v[j:j+n] for j in range(0,len(v),n)]
def contract(s,u):
    if not set(s).issubset(u):return None
    t=next(i for i in u if i not in s)
    return t,(-1)**u.index(t)
def koszul(T,h,q,sw):
    n,m=len(T[0]),len(T[0][0])
    if sw:n,m=m,n
    X=list(combinations(range(q),h));Y=list(combinations(range(q),h+1))
    M=zero(len(X)*n,len(Y)*m)
    for aa,s in enumerate(X):
        for bb,u in enumerate(Y):
            z=contract(s,u)
            if z is None:continue
            t,sg=z
            W=tr(T[t]) if sw else T[t]
            for i,a in enumerate(W):
                for j,v in enumerate(a):M[aa*n+i][bb*m+j]=sg*v
    off=[i*n+j for i,s in enumerate(X) if any(x>h for x in s) for j in range(n)]
    face=[[X.index(tuple(j for j in range(h+1) if j!=i))*n+j for j in range(n)] for i in range(h+1)]
    return M,off,face
def tensor(A,B,C):
    return [fromflat([sum(v) for v in zip(*[[t*w for w in kv(b,c)] for t,b,c in zip(x,B,C)])],len(C[0])) for x in tr(A)]
def wedges(A):
    return [[a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(len(a)),2)] for a,b in combinations(A,2)]
def check_fixture(A,B,C,q,h,p,checkonly=False):
    r=len(A);nB=len(B[0]);nC=len(C[0]);j0=len(list(combinations(range(q-1),h)))
    heads=[a[:min(h+1,q-h)] for a in A]
    if len(set(tuple(int(x*pow(int(a[0]),-1,p))%p for x in a) for a in heads))!=r:return False
    if rank(colmat([kv(b,c) for b,c in zip(B,C)]),p)!=r:return False
    T=tensor(A,B,C)
    Ws=[]
    for hh,sw in [(h,False),(q-h-1,True)]:
        M,off,face=koszul(T,hh,q,sw)
        imM=im(M,p)
        if len(imM[0])!=r*j0:return False
        F=rows(imM,off)
        if rank(F,p)!=r*j0-r:return False
        local=B if not sw else C
        target=[a[:hh+1] for a in A]
        V0=colmat([kv(d,b) for d,b in zip(target,local)])
        if rank(V0,p)!=r:return False
        Wedge=colmat([kv(x,y) for x,y in zip(wedges(target),wedges(local))])
        if rank(Wedge,p)!=r*(r-1)//2:return False
        if checkonly:continue
        assert rank(M)==r*j0 and rank(F)==r*j0-r
        Nbank=mul(imM,ker(F,p));n=len(local[0])
        coords=sum(face,[])
        U=rows(Nbank,coords)
        U=[[x*(-1)**(t//n) for x in a] for t,a in enumerate(U)]
        X=lsolve(U,V0,p)
        assert mul(U,X)==V0 and rank(X,p)==r
        ij=[(i,j) for i in range(r) for j in range(i,r)]
        def Qmap(x):
            return [x[a*n+b][aa*n+bb]-x[a*n+bb][aa*n+b] for a,aa in combinations(range(hh+1),2) for b,bb in combinations(range(n),2)]
        deg=[]
        for i,j in ij:
            e=zero(r,r);e[i][j]=e[j][i]=Q(1)
            deg.append(Qmap(mul(mul(U,e),tr(U))))
        F2=colmat(deg)
        assert rank(F2,p)==r*(r-1)//2
        for t,(i,j) in enumerate(combinations(range(r),2)):
            a=cols(X,[i]);b=cols(X,[j])
            test=Qmap(mul(mul(U,add(mul(a,tr(b)),mul(b,tr(a)))),tr(U)))
            assert test==[row[t] for row in Wedge]
        Ws.append((U,X,F2,n,hh))
    if checkonly:return True
    return T,Ws
def one(q,h,p,n,r,seed):
    rng=Random(seed); tries=0
    while True:
        tries+=1
        A=[[Q(1)]+[Q(rng.randrange(p)) for _ in range(q-1)] for _ in range(r)]
        B=[[Q(rng.randrange(p)) for _ in range(n)] for _ in range(r)]
        C=[[Q(rng.randrange(p)) for _ in range(n)] for _ in range(r)]
        if check_fixture(A,B,C,q,h,p,True):break
        assert tries<3000
    T,Ws=check_fixture(A,B,C,q,h,p)
    calc=[]
    for U,X,F,n,hh in Ws:
        D=ker(F,p);k=len(D[0]);assert k==r
        Bs=[]
        ij=[(i,j) for i in range(r) for j in range(i,r)]
        for col in tr(D):
            Z=zero(r,r)
            for (i,j),val in zip(ij,col):Z[i][j]=Z[j][i]=val
            Bs.append(Z)
        Bwant=mul(X,tr(X))
        goal=[[Bwant[i][j]] for i,j in ij]
        w=mod(lsolve(D,goal,p),p)
        S0=zero(r,r)
        for M,[t] in zip(Bs,w):S0=madd(S0,M,t)
        assert rank(S0,p)==r 
        J=[mul(M,inv(S0)) for M in Bs]
        for j in J:assert not any(flat(sub(mul(j,X),mul(X,diag([mul(mul(inv(X),j),X)[i][i] for i in range(r)])))))
        B1=U[:n];Ds=colmat([flat(mul(B1,M)) for M in J])
        H=[]
        for a in range(min(h+1,q-h)):
            Ba=U[a*n:(a+1)*n]
            P=lsolve(Ds,[[x] for x in flat(Ba)],p)
            Ha=zero(r,r)
            for M,[t] in zip(J,P):Ha=madd(Ha,M,t)
            assert mul(B1,Ha)==Ba
            assert mul(Ha,X)==mul(X,diag([vv[a]/vv[0] for vv in A]))
            H.append(Ha)
        calc.append((B1,H,X))
    B1,H,X=calc[0];C1,G,Y=calc[1]
    F=sum([sub(cn(M,I(r)),cn(I(r),N)) for M,N in zip(H,G)],[])
    assert rank(F,p)==r*r-r and rank(F)==r*r-r
    Q0=ker(F,p)
    V=mul(cn(B1,C1),Q0)
    D0=colmat([kv(b,c) for b,c in zip(B,C)])
    S=lsolve(V,D0,p)
    assert mul(V,S)==D0 and rank(S,p)==r
    TV=colmat([flat(Ta) for Ta in T])
    assert mul(V,lsolve(V,TV,p))==TV
    return dict(q=q,h=h,p=p,n=n,r=r,tested=tries,flattening_rank=r*len(list(combinations(range(q-1),h))),mixed_wedge_rank=r*(r-1)//2,matched_rational_space_dimension=len(V[0]),verified_tensor_coefficients=q*n*n)
print(json.dumps(dict(status='PASS',fixtures=[one(5,2,2,4,4,581),one(5,2,5,4,5,316)]),indent=2))
