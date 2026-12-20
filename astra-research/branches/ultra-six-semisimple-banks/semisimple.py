#!/usr/bin/env python3
"""Semisimple ordinary-product ghost bank allocation with exact native witnesses."""
from pathlib import Path
import sys
OUT=Path(__file__).resolve().parent
sys.path.insert(0,str(OUT.parent/'ultra-six-quiver-corners'))
from field_graph import *
from itertools import combinations,combinations_with_replacement
from collections import Counter,deque


def polyproduct(A,B):
    z=[Q(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        if x:
            for j,y in enumerate(B):z[i+j]+=x*y
    return tuple(z)


def psum(A,V,n):
    return tuple(sum(a*v[i]for a,v in zip(A,V))for i in range(n))


class Factor(Field):
    def __init__(self,p):
        p=tuple(map(Q,p))
        if len(p)>1:super().__init__(p)
        else:
            assert len(p)==1
            self.p=p;self.g=1;self.I=((Q(1),),);self.one=(Q(1),);self.O=(Q(0),);self.theta=(-p[0],)

    def theta_powers(self,d):
        X=[self.one]
        for i in range(1,d):X.append(self.mul(X[-1],self.theta))
        return tuple(X)


def annihilator_on(P,T,n):
    """P is monic with the leading coefficient omitted, column map notation."""
    h=len(P);S=powers(T,h+1,n)
    U=[psum((*P,Q(1)),[A[i]for A in S],n)for i in range(n)]
    return tuple(null(list(zip(*U)),n))


def flatten(x):return tuple(t for a in x for t in a)


def native_matrix(X,F):
    """Rows are A-linear functionals on the quotient evaluated on native constants."""
    H=[]
    for i in range(len(X[0])):
        for b in F.I:
            Y=tuple(F.mul(v[i],b)for v in X)
            H.append(tuple(zip(*Y)))
    return tuple(H)


def prepare(factors,n,A,B):
    fs=tuple(tuple(map(Q,f))for f in factors);assert len(set(fs))==len(fs)and fs
    K=tuple(Factor(f)for f in fs);q=(Q(1),)
    for f in fs:q=polyproduct(q,(*f,Q(1)))
    p=q[:-1];d=len(p);b0=tuple(eye(n))
    S=jetmodule(B,p,n)
    if S is None:return None,'dual jet consistency'
    U,V=S;s=len(U);m=n-s;TV=tuple(solve_columns(U,x)for x in V)
    JP=[U]
    for j in range(1,d):JP.append(tuple(value(S,x)for x in JP[-1]))
    for A0 in A:
        assert len(A0)==d
        if any(sum(dot(x,J[k])for x,J in zip(A0,JP))for k in range(s)):return None,'A relation fails in fixed C quotient'
    forced=tuple(len(annihilator_on(h,TV,s))//len(h)for h in fs)
    assert sum(len(h)*f for h,f in zip(fs,forced))==s
    W=tuple(null(U,n));X=[]
    for F in K:
        J=F.theta_powers(d)
        rel=[tuple(psum(u,J,F.g)for u in zip(*A0))for A0 in A]
        R=F.rowspace(rel);I={i for i,w in R}
        def native(x):return tuple(w for i,w in enumerate(F.reduce(tuple(scale(F.one,t)for t in x),R))if i not in I)
        X.append(tuple(map(native,b0)))
    if len(subspace(tuple(t for Y in X for t in flatten(Y[i]))for i in range(n)))!=n:return None,'constants killed by relations'
    return dict(p=p,K=K,n=n,m=m,s=s,U=U,TV=TV,forced=forced,W=W,X=X),None


def native_rows(data):
    return tuple(native_matrix(X,F)for X,F in zip(data['X'],data['K']))


def ind(X):
    """The row space dimension is unchanged by scaled integer coefficient storage."""
    return len(subspace(X))


def qintersection(groups,q):
    """Deterministic rational linear/partition matroid intersection, with witness of maximality."""
    points=[(h,i,v)for h,B in enumerate(groups)for i,v in enumerate(B)if any(v)]
    goal=sum(q);I=set();outside=set(range(len(points)))
    while len(I)<goal:
        P=tuple(sorted(I));IP=[points[j][2]for j in P];stat=Counter(points[j][0]for j in P)
        # All rows for this projection chart share a fixed physical dimension.
        B={}
        for k,r in enumerate(IP):
            v=list(r);z=[Q(int(i==k))for i in range(len(IP))]
            for j,(u,s)in sorted(B.items()):
                if v[j]:c=v[j];v=list(sub(v,scale(u,c)));z=list(sub(z,scale(s,c)))
            j=next((i for i,x in enumerate(v)if x),None);assert j is not None
            c=v[j];B[j]=(scale(v,1/c),scale(z,1/c))
        X={};src=[]
        for j in sorted(outside):
            x=list(points[j][2]);y=[Q(0)]*len(IP)
            for k,(u,s)in sorted(B.items()):
                if x[k]:c=x[k];x=list(sub(x,scale(u,c)));y=list(add(y,scale(s,c)))
            if any(x):X[j]=set(P);src.append(j)
            else:X[j]={k for k,a in zip(P,y)if a}
        end=None;prev={j:None for j in src};todo=deque(src)
        while todo:
            i=todo.popleft()
            if i in outside:
                h=points[i][0]
                if stat[h]<q[h]:end=i;break
                adj=[j for j in P if points[j][0]==h]
            else:adj=[j for j in sorted(outside)if i in X[j]]
            for j in adj:
                if j not in prev:prev[j]=i;todo.append(j)
        if end is None:
            # Standard matroid-intersection bound r_linear(E\reachable)+r_partition(reachable).
            R=set(prev);c=Counter(points[i][0]for i in R)
            a=ind(points[i][2]for i in set(range(len(points)))-R);b=sum(min(q[h],c[h])for h in range(len(q)))
            assert a+b==len(I)<goal,(a,b,len(I),goal)
            J=tuple(h for h in range(len(q))if c[h]<q[h]);needed=sum(q[h]for h in J)
            observed=ind(v for h in J for v in groups[h]);assert observed<needed
            return None,dict(linear=a,partition=b,reached=len(R),total=len(points),factor_subset=J,required=needed,available=observed)
        Z=set()
        while end is not None:Z.add(end);end=prev[end]
        I^=Z;outside=set(range(len(points)))-I
        assert ind(points[j][2]for j in I)==len(I) and all(v<=q[h]for h,v in Counter(points[j][0]for j in I).items())
    return tuple(points[j][:2]for j in sorted(I)),None


def quotas(data,count):
    K=data['K'];m=data['m'];F=data['forced'];assert len(count)==len(K)
    q=tuple(k-f for k,f in zip(count,F))
    if any(v<0 for v in q)or sum(v*a.g for v,a in zip(q,K))!=m:return None,'inconsistent multiplicities'
    Y=native_rows(data);W=data['W'];row=[tuple(tuple(dot(y,x)for x in W)for u in H for y in u)for H in Y]
    Z,Q0=qintersection(row,[v*a.g for v,a in zip(q,K)])
    if Z is None:return None,Q0
    return q,None


def rows_to_T(D,blocks):
    n,s,U,TV,K=D['n'],D['s'],D['U'],D['TV'],D['K'];Z=[]
    for i in range(n):Z.append(tuple(x[i]for x in U)+tuple(v[i]for j,V in blocks for v in V))
    if len(Z[0])!=n or ind(Z)!=n:return None
    Y=[]
    for z in Z:
        y=tuple(dot(z[:s],u)for u in TV);i=s
        for j,V in blocks:
            F=K[j];y+=F.mul(F.theta,z[i:i+F.g]);i+=F.g
        Y.append(solve_columns(Z,y))
    assert all(v is not None for v in Y)
    return tuple(transpose(tuple(Y)))


def check(D,T,A,B):
    n=D['n'];p=D['p'];g=len(p);R=powers(T,g+1,n)
    assert all(not any(psum((*p,Q(1)),[X[i]for X in R],n))for i in range(n))
    for V in A:
        XZ=tuple(tx(transpose(s),u)for s,u in zip(R,V));assert not any(psum((1,)*g,XZ,n))
    for V in B:assert all(tx(s,V[0])==tuple(v)for s,v in zip(R,V))


def random_blocks(D,q,rng):
    C=[];n=D['n'];N=n+D['m']
    for i,(X,F,a)in enumerate(zip(D['X'],D['K'],q)):
        K=len(X[0]);g=F.g
        for j in range(a):
            V=tuple(tuple(Q(rng.randrange(-(N+1),N+2))for _ in range(g))for k in range(K))
            U=tuple(transpose(tuple(F.dots(v,V)for v in X)))
            C.append((i,U))
    return C


def fixed(factors,A,B,n,count,rng,attempts=25):
    D,err=prepare(factors,n,A,B)
    if D is None:return None,err
    q,err=quotas(D,count)
    if q is None:return None,err
    for k in range(attempts):
        C=random_blocks(D,q,rng);T=rows_to_T(D,C)
        if T is not None:
            check(D,T,A,B)
            c=tuple(len(annihilator_on(F.p,T,n))//F.g for F in D['K']);assert c==tuple(count)
            return T,dict(multiplicities=c,attempt=k+1,blocks=len(C))
    return None,'unresolved native sampling'


def small_catalog(D):
    W=D['W'];n=D['n'];B=[]
    for j,E in enumerate(native_rows(D)):
        g=D['K'][j].g
        if g>2:raise ValueError('small exact catalogue needs degree at most two')
        seen=set()
        for t in range(1,g+1):
            for I in combinations_with_replacement(range(len(E)),t):
                H=tuple(psum((Q(1),)*t,X,n)for X in zip(*(E[i]for i in I)))
                U=tuple(tuple(dot(u,x)for x in W)for u in H)
                if ind(U)<g:continue
                key=subspace(U)
                if key in seen:continue
                seen.add(key);B.append((j,U,H))
    return B


def paired_catalog(B,n,s):
    if not 0<=s<=n or (n-s)%2:return ()
    z=(Q(0),)*s;g=(Q(0),)*n;Y=[]
    for i,(j,U,H)in enumerate(B):
        if len(U)==2:
            Y.append((i,(*U[0],*z),(*U[1],*z)))
        else:
            Y.extend((i,(*U[0],*z),(*g,*e))for e in eye(s))
    return Y


def full_parity(P,N,rng,attempts=16):
    """Reference numerical Pfaffian search; returns only exactly certified independent pairs."""
    if not N:return ()
    if N%2 or 2*len(P)<N:return None
    W=[tuple(tuple(a[i]*b[j]-b[i]*a[j]for j in range(N))for i in range(N))for _,a,b in P]
    for k in range(attempts):
        c=[Q(rng.randrange(1,2*N+3))for _ in W]
        Z=[list(psum(c,v,N))for v in zip(*W)]
        if ind(Z)!=N:continue
        keep=[]
        for j,B in enumerate(W):
            R=[list(sub(v,scale(u,c[j])))for v,u in zip(Z,B)]
            if ind(R)==N:Z=R
            else:keep.append(j)
        assert len(keep)*2==N and ind(row for j in keep for row in P[j][1:])==N
        return tuple(P[j][0]for j in keep)
    return None


def adaptive_small(factors,A,B,n,rng,attempts=16):
    D,err=prepare(factors,n,A,B)
    if D is None:return None,err
    C=small_catalog(D);m=D['m']
    for s in range(m%2,m+1,2):
        P=paired_catalog(C,m,s)
        Q0=full_parity(P,m+s,rng,attempts)
        if Q0 is None:continue
        K=[(C[i][0],C[i][2])for i in Q0]
        assert len(set(Q0))==len(Q0)
        T=rows_to_T(D,K);assert T is not None;check(D,T,A,B)
        c=tuple(len(annihilator_on(F.p,T,n))//F.g for F in D['K'])
        return T,dict(multiplicities=c,singletons=s,catalogue=len(C))
    return None,'no pivot found (reference randomized parity, not a proof of absence)'


def pqbasis(f,m,n):
    """Direct sum of standard field companion blocks."""
    R=[]
    for p,k in zip(f,m):
        g=len(p);T=companion_vector(p,g)
        for i in range(k):
            l=len(R);R.extend((Q(0),)*l+u+(Q(0),)*(n-l-g)for u in T)
    assert len(R)==n
    return tuple(R)


def prand(f,count,n,rng):
    K=tuple(tuple(map(Q,p))for p in f);d=sum(map(len,K));T=conjugate(pqbasis(K,count,n),rng);R=powers(T,d,n);Y=tuple(transpose(X)for X in R)
    def v():return tuple(Q(rng.randrange(-2,3))for j in range(n))
    P=[];B=[]
    for j in range(rng.randrange(1,n+1)):
        U=[v()for i in range(d-1)];x=psum((1,)*(d-1),[tx(R,y)for R,y in zip(Y[1:],U)],n);P.append((scale(x,-1),*U))
    for j in range(rng.randrange(0,3)):
        x=v();B.append(tuple(tx(S,x)for S in R))
    return P,B


def fixtures():
    rng=random.Random(6318);p=0;z=0;q=0
    for n in range(3,10):
        for j in range(8):
            K=((0,),(-1,),(-2,0),(1,0));u=rng.randrange(0,n//2+1);v=rng.randrange(0,(n-2*u)//2+1);r=rng.randrange(0,n-2*(u+v)+1);m=(r,n-2*(u+v)-r,u,v)
            A,B=prand(K,m,n,rng);T,U=fixed(K,A,B,n,m,rng);assert T is not None,(n,j,U);p+=1
            T,U=adaptive_small(K,A,B,n,rng);assert T is not None,(n,j,U);z+=1
    for t in range(160):
        n=rng.randrange(1,8);d=rng.randrange(1,5);J=[tuple(tuple(Q(rng.randrange(-2,3))for k in range(n))for i in range(rng.randrange(n+1)))for h in range(d)];m=tuple(rng.randrange(0,n+1)for h in range(d));A,E=qintersection(J,m)
        truth=all(ind(v for h in y for v in J[h])>=sum(m[h]for h in y)for y in (x for k in range(d+1)for x in combinations(range(d),k)))
        assert (A is not None)==truth,(n,J,m,A,E);q+=1
    return dict(exact_fixed=p,exact_adaptive=z,matroid_orbit_audits=q)

if __name__=='__main__':print(json.dumps(fixtures(),sort_keys=True))
