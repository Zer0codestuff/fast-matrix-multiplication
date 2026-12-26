#!/usr/bin/env python3
"""Exact replay of the constant-chain extraction, Fitting split/descent,
segmented and grid crossing solves. Synthetic degree-minimal polynomial
kernels and a tiny test-only regular similarity solver supply the credited
minimal-basis and Frobenius primitives; this is not a benchmarking harness."""
import itertools, json, random
from collections import Counter
RNG = random.Random(327419092)
C = Counter()

def trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def rempoly(a,b,p):
    a=trim(a[:]); b=trim(b[:])
    for k in range(len(a)-len(b),-1,-1):
        t=a[k+len(b)-1]*pow(b[-1],-1,p)%p
        for j,z in enumerate(b): a[k+j]=(a[k+j]-t*z)%p
    return trim(a)

class Field:
    def __init__(self,p,r=1):
        self.p,self.r,self.q=p,r,p**r
        self.f=None
        if r>1:
            for cs in itertools.product(range(p),repeat=r):
                if not cs[0]: continue
                f=list(cs)+[1]
                if all(rempoly(f,list(g)+[1],p)
                       for d in range(1,r//2+1)
                       for g in itertools.product(range(p),repeat=d)):
                    self.f=f; break
            assert self.f
        self.ad=[[self.addraw(i,j) for j in range(self.q)] for i in range(self.q)]
        self.mu=[[self.mulraw(i,j) for j in range(self.q)] for i in range(self.q)]
        self.ne=[next(j for j in range(self.q) if self.ad[i][j]==0) for i in range(self.q)]
        self.iv=[0]+[next(j for j in range(self.q) if self.mu[i][j]==1) for i in range(1,self.q)]
    def digits(self,a):
        return [(a//self.p**i)%self.p for i in range(self.r)]
    def encode(self,a):
        return sum((x%self.p)*self.p**i for i,x in enumerate(a))
    def addraw(self,a,b):
        if self.r==1:return (a+b)%self.p
        return self.encode([x+y for x,y in zip(self.digits(a),self.digits(b))])
    def mulraw(self,a,b):
        if self.r==1:return a*b%self.p
        c=[0]*(2*self.r-1)
        for i,x in enumerate(self.digits(a)):
            for j,y in enumerate(self.digits(b)):c[i+j]+=x*y
        for k in range(len(c)-1,self.r-1,-1):
            for j in range(self.r):c[k-self.r+j]-=c[k]*self.f[j]
        return self.encode(c[:self.r])

class Mat:
    def __init__(self,f,m,n,a=None):
        self.f,self.m,self.n=f,m,n
        self.a=[[0]*n for _ in range(m)] if a is None else [list(x) for x in a]
        assert len(self.a)==m and all(len(x)==n for x in self.a)
    def eq(self,b):return self.m==b.m and self.n==b.n and self.a==b.a
    def plus(self,b):
        assert (self.m,self.n)==(b.m,b.n)
        a=self.f.ad
        return Mat(self.f,self.m,self.n,[[a[x][y] for x,y in zip(u,v)] for u,v in zip(self.a,b.a)])
    def neg(self):
        return Mat(self.f,self.m,self.n,[[self.f.ne[x] for x in row] for row in self.a])
    def minus(self,b):return self.plus(b.neg())
    def scale(self,s):
        return Mat(self.f,self.m,self.n,[[self.f.mu[s][x] for x in row] for row in self.a])
    def mm(self,b):
        assert self.n==b.m
        c=Mat(self.f,self.m,b.n);ad,mu=self.f.ad,self.f.mu
        for i in range(self.m):
            for k,x in enumerate(self.a[i]):
                if x:
                    c.a[i]=[ad[u][mu[x][v]] for u,v in zip(c.a[i],b.a[k])]
        return c
    def T(self):return Mat(self.f,self.n,self.m,[[self.a[i][j] for i in range(self.m)] for j in range(self.n)])
    def sub(self,ii,jj):
        ii,jj=list(ii),list(jj)
        return Mat(self.f,len(ii),len(jj),[[self.a[i][j] for j in jj] for i in ii])
    def block(self,i,j,m,n):return self.sub(range(i,i+m),range(j,j+n))
    def put(self,i,j,b):
        for k in range(b.m):self.a[i+k][j:j+b.n]=b.a[k][:]
    def field(self,f):return Mat(f,self.m,self.n,self.a)
    def pow(self,n):
        assert self.m==self.n
        z=eye(self.f,self.n);t=self
        while n:
            if n&1:z=z.mm(t)
            t=t.mm(t);n//=2
        return z
    def rref(self):
        a=[x[:] for x in self.a];f=self.f;row=0;ps=[]
        for j in range(self.n):
            k=next((k for k in range(row,self.m) if a[k][j]),None)
            if k is None:continue
            a[row],a[k]=a[k],a[row]
            a[row]=[f.mu[f.iv[a[row][j]]][x] for x in a[row]]
            for k in range(self.m):
                if k==row or not a[k][j]:continue
                s=f.ne[a[k][j]]
                a[k]=[f.ad[x][f.mu[s][y]] for x,y in zip(a[k],a[row])]
            ps.append(j);row+=1
            if row==self.m:break
        return Mat(f,self.m,self.n,a),ps
    def rank(self):return len(self.rref()[1])
    def basis(self):
        return self.sub(range(self.m),self.rref()[1])
    def kernel(self):
        r,ps=self.rref();js=[j for j in range(self.n) if j not in ps]
        x=Mat(self.f,self.n,len(js))
        for a,j in enumerate(js):
            x.a[j][a]=1
            for i,k in enumerate(ps):x.a[k][a]=self.f.ne[r.a[i][j]]
        assert self.mm(x).eq(Mat(self.f,self.m,x.n))
        return x
    def inv(self):
        assert self.n==self.m
        z,ps=hor(self,eye(self.f,self.n)).rref()
        assert ps==list(range(self.n))
        return z.block(0,self.n,self.n,self.n)
    def zero(self):return not any(any(x) for x in self.a)

def eye(f,n):
    a=Mat(f,n,n)
    for i in range(n):a.a[i][i]=1
    return a
def hor(*xs):
    f,m=xs[0].f,xs[0].m
    assert all(x.m==m for x in xs)
    z=Mat(f,m,sum(x.n for x in xs));j=0
    for x in xs:z.put(0,j,x);j+=x.n
    return z
def vert(*xs):return hor(*(x.T() for x in xs)).T()
def diag(f,xs):
    z=Mat(f,sum(x.m for x in xs),sum(x.n for x in xs));i=j=0
    for x in xs:z.put(i,j,x);i+=x.m;j+=x.n
    return z
def rnd(f,m,n):return Mat(f,m,n,[[RNG.randrange(f.q) for _ in range(n)] for _ in range(m)])
def invrnd(f,n):
    a=eye(f,n)
    for k in range(5*n+5):
        if n<2:break
        i,j=RNG.sample(range(n),2);s=RNG.randrange(1,f.q)
        if k%5==0:a.a[i],a.a[j]=a.a[j],a.a[i]
        else:a.a[i]=[f.ad[x][f.mu[s][y]] for x,y in zip(a.a[i],a.a[j])]
    return a
def right(f,e):
    a,b=Mat(f,e,e+1),Mat(f,e,e+1)
    for i in range(e):a.a[i][i+1]=b.a[i][i]=1
    return a,b
def companion(f,coeff):
    d=len(coeff);a=Mat(f,d,d)
    for i in range(d-1):a.a[i+1][i]=1
    for i,c in enumerate(coeff):a.a[i][-1]=f.ne[c]
    return a
def chainmix(f,U,es,N):
    """Degree-compatible unimodular polynomial mixes, including literal padding."""
    sizes=[];s=0
    for e in es:sizes.append((e,U.sub(range(U.m),range(s,s+e+1))));s+=e+1
    assert s<=U.n
    for _ in range(N-U.m):sizes.append((0,None))
    origins=[]
    for e,u in sizes:
        if u is None:
            k=sum(1 for _,z in origins if z.m==N and z.block(0,0,U.m,z.n).zero())
            z=Mat(f,N,1);z.a[U.m+k][0]=1
        else:
            z=Mat(f,N,e+1);z.put(0,0,u)
        origins.append((e,z))
    origins.sort(key=lambda q:q[0])
    mixed=[];start=0
    for e,gg in itertools.groupby(origins,key=lambda q:q[0]):
        grp=list(gg);g=len(grp);S=invrnd(f,g)
        for j in range(g):
            v=Mat(f,N,e+1)
            for i,(_,z) in enumerate(grp):v=v.plus(z.scale(S.a[i][j]))
            for e0,z in origins[:start]:
                for k in range(e-e0+1):
                    t=RNG.randrange(f.q)
                    for l in range(e0+1):
                        for i in range(N):
                            v.a[i][k+l]=f.ad[v.a[i][k+l]][f.mu[t][z.a[i][l]]]
            mixed.append((e,v))
        start+=g
    # Deliberately reorder computed polynomial generators.
    RNG.shuffle(mixed);mixed.sort(key=lambda q:q[0])
    constants=[v.block(0,0,U.m,1) for e,v in mixed if e==0]
    con=hor(*constants).basis() if constants else Mat(f,U.m,0)
    out=[(0,con.block(0,j,U.m,1)) for j in range(con.n)]
    out.extend((e,v.block(0,0,U.m,e+1)) for e,v in mixed if e)
    assert [e for e,_ in out]==sorted(es)
    C['padded_dummy_directions']+=N-U.m
    C['mixed_polynomial_generators']+=len(mixed)
    return out
def chains(f,A,B,xs):
    us=[];ws=[]
    for e,u in xs:
        a,b=A.mm(u),B.mm(u)
        assert a.block(0,0,a.m,1).zero() and b.block(0,e,b.m,1).zero()
        w=b.block(0,0,b.m,e)
        assert a.block(0,1,a.m,e).eq(w)
        us.append(u);ws.append(w);C['chain_coefficients']+=e+1
    U=hor(*us) if us else Mat(f,A.n,0)
    W=hor(*ws) if ws else Mat(f,A.m,0)
    assert U.rank()==U.n and W.rank()==W.n
    return U,W
def lift(D):
    ps=D.rref()[1];assert len(ps)==D.m
    v=Mat(D.f,D.n,D.m);z=D.sub(range(D.m),ps).inv()
    for i,j in enumerate(ps):v.a[j]=z.a[i][:]
    assert D.mm(v).eq(eye(D.f,D.m));return v
def extend(U,D):
    assert D.mm(U).zero()
    v=hor(U,D.kernel()).basis()
    assert v.block(0,0,U.m,U.n).eq(U)
    return v.block(0,U.n,U.m,v.n-U.n)

def determinant_nonzero_shift(A,B):
    # Small-test exhaustive evaluation identifies shift; manuscript credits
    # fast polynomial determinant and multipoint evaluation.
    f=A.f;r=1
    while f.p**r<=A.n:r+=1
    E=Field(f.p,r) if r>1 else f
    a,b=A.field(E),B.field(E)
    for s in range(E.q):
        z=a.minus(b.scale(s))
        if z.rank()==A.n:
            if r>1:
                C['extension_fitting_splits']+=1
                if s>=f.p:C['strictly_extension_shifts']+=1
            return z.inv().mm(b)
    raise AssertionError('regular pencil has no shift')
def conjugate_test_only(A,F0):
    # Solve A X=X F0 on tiny fixture dimensions, then random combinations
    # until invertible. This independently checks the credited regular
    # similarity interface, not the NPV complexity.
    assert A.n==A.m==F0.n==F0.m
    d=A.n;f=A.f
    if not d:return eye(f,0)
    M=Mat(f,d*d,d*d)
    for i in range(d):
        for j in range(d):
            for k in range(d):
                M.a[i*d+j][k*d+j]=f.ad[M.a[i*d+j][k*d+j]][A.a[i][k]]
                M.a[i*d+j][i*d+k]=f.ad[M.a[i*d+j][i*d+k]][f.ne[F0.a[k][j]]]
    K=M.kernel()
    for _ in range(3000):
        z=K.mm(rnd(f,K.n,1))
        X=Mat(f,d,d,[[z.a[i*d+j][0] for j in range(d)] for i in range(d)])
        if X.rank()==d:
            assert A.mm(X).eq(X.mm(F0));C['test_only_regular_similarity_cells']+=d*d
            return X
    raise AssertionError('test-only similarity sampler failed')
def regsplit(A,B,F0,J0):
    f=A.f;g=A.n
    if not g:return eye(f,0),eye(f,0)
    T=determinant_nonzero_shift(A,B);Tg=T.pow(g)
    U=hor(Tg.basis(),Tg.kernel())
    d=Tg.rank()
    P=U.mm(diag(T.f,[eye(T.f,d),Mat(T.f,g-d,g-d)])).mm(U.inv())
    assert all(x<f.p for row in P.a for x in row)
    P=P.field(f);assert P.mm(P).eq(P)
    uf=P.basis();ui=eye(f,g).minus(P).basis()
    vf=B.mm(uf);vi=A.mm(ui)
    u,v=hor(uf,ui),hor(vf,vi)
    aa=v.inv().mm(A).mm(u);bb=v.inv().mm(B).mm(u)
    C['base_field_projector_cells']+=g*g
    assert d==F0.n and g-d==J0.n
    F=aa.block(0,0,d,d);J=bb.block(d,d,g-d,g-d)
    assert aa.eq(diag(f,[F,eye(f,g-d)]))
    assert bb.eq(diag(f,[eye(f,d),J]))
    assert J.pow(g).zero()
    S=diag(f,[conjugate_test_only(F,F0),conjugate_test_only(J,J0)])
    return u.mm(S),v.mm(S)

def scan_solve(es,A,B,c,d,forward):
    f=A.f;g=A.n
    if forward:T=B.inv().mm(A);h=c.minus(d.mm(T))
    else:T=A.inv().mm(B);h=d.minus(c.mm(T))
    off=0;order=[];starts=[]
    for e in es:
        inds=list(range(off,off+e))
        if not forward:inds.reverse()
        for k,i in enumerate(inds):order.append(i);starts.append(len(order)-1-k)
        off+=e
    H=h.sub(order,range(g));powT=T;span=1
    while span<max(es,default=0):
        Z=Mat(f,H.m,g)
        for i,start in enumerate(starts):
            if i-span>=start:Z.a[i]=H.a[i-span][:]
        H=H.plus(Z.mm(powT));powT=powT.mm(powT);span*=2
        C['segmented_scan_rounds']+=1
    # Independently compare all prefix values against literal row recurrence.
    old=Mat(f,1,g)
    for i,start in enumerate(starts):
        if i==start:old=Mat(f,1,g)
        old=old.mm(T).plus(h.block(order[i],0,1,g))
        assert old.eq(H.block(i,0,1,g));C['segmented_scan_cells']+=g
    X=Mat(f,sum(e+1 for e in es),g);Y=Mat(f,sum(es),g)
    k=o=t=0
    for e in es:
        for i in range(e):
            dest=t+i+1 if forward else t+e-1-i
            X.a[dest]=H.a[k+i][:]
        base=X.block(t+(0 if forward else 1),0,e,g)
        rhs=d.block(o,0,e,g) if forward else c.block(o,0,e,g)
        Y.put(o,0,base.minus(rhs).mm((B if forward else A).inv()))
        k+=e;o+=e;t+=e+1
    AR=diag(f,[right(f,e)[0] for e in es]);BR=diag(f,[right(f,e)[1] for e in es])
    assert AR.mm(X).minus(Y.mm(A)).eq(c)
    assert BR.mm(X).minus(Y.mm(B)).eq(d)
    C['right_regular_equation_cells']+=2*c.m*c.n
    return X,Y

def grid(es,hs,c,d):
    f=c.f;X=Mat(f,sum(e+1 for e in es),sum(hs));Y=Mat(f,sum(es),sum(h+1 for h in hs))
    i=ii=0
    for e in es:
        j=jj=0
        for h in hs:
            x=Mat(f,e+1,h);y=Mat(f,e,h+1)
            ca=c.block(i,j,e,h);da=d.block(i,j,e,h)
            if e and h:
                # Traverse every anti-diagonal from its top/right endpoint.
                for t in range(e+1):
                    for l in range(h):
                        if t>0 and l+1<h:
                            x.a[t][l]=f.ad[x.a[t-1][l+1]][f.ad[ca.a[t-1][l]][f.ne[da.a[t-1][l+1]]]]
                for t in range(e):
                    for l in range(h):y.a[t][l]=f.ad[x.a[t][l]][f.ne[da.a[t][l]]]
                    y.a[t][h]=f.ad[x.a[t+1][h-1]][f.ne[ca.a[t][h-1]]]
            X.put(ii,j,x);Y.put(i,jj,y)
            j+=h;jj+=h+1
        i+=e;ii+=e+1
    AR=diag(f,[right(f,e)[0] for e in es]);BR=diag(f,[right(f,e)[1] for e in es])
    AL=diag(f,[right(f,h)[0].T() for h in hs]);BL=diag(f,[right(f,h)[1].T() for h in hs])
    assert AR.mm(X).minus(Y.mm(AL)).eq(c)
    assert BR.mm(X).minus(Y.mm(BL)).eq(d)
    C['grid_equation_cells']+=2*c.m*c.n
    return X,Y

def one(f,es,hs,fs,js):
    es,hs=sorted(es),sorted(hs)
    AR=diag(f,[right(f,e)[0] for e in es]);BR=diag(f,[right(f,e)[1] for e in es])
    AL=diag(f,[right(f,h)[0].T() for h in hs]);BL=diag(f,[right(f,h)[1].T() for h in hs])
    F0=diag(f,[companion(f,c) for c in fs]);J0=diag(f,[companion(f,[0]*j) for j in js])
    AG=diag(f,[F0,eye(f,J0.n)]);BG=diag(f,[eye(f,F0.n),J0])
    AC,BC=diag(f,[AR,AG,AL]),diag(f,[BR,BG,BL])
    m,n=AC.m,AC.n;N=max(m,n)
    u,v=invrnd(f,n),invrnd(f,m)
    A=v.mm(AC).mm(u.inv());B=v.mm(BC).mm(u.inv())
    q=chainmix(f,u,es,N)
    # Left canonical chains are columns of the inverse transpose target basis,
    # with their actual left block coordinates moved to the first slots.
    left=v.inv().T().block(0,AR.m+AG.m,m,AL.m)
    l=chainmix(f,left,hs,N)
    UR,WR=chains(f,A,B,q)
    DTW,DTU=chains(f,A.T(),B.T(),l);DW,DU=DTW.T(),DTU.T()
    assert DW.mm(A).eq(AL.mm(DU)) and DW.mm(B).eq(BL.mm(DU))
    assert DW.mm(WR).zero() and DU.mm(UR).zero()
    UG,WG=extend(UR,DU),extend(WR,DW)
    UL,WL=lift(DU),lift(DW)
    u0,v0=hor(UR,UG,UL),hor(WR,WG,WL)
    a,b=v0.inv().mm(A).mm(u0),v0.inv().mm(B).mm(u0)
    r,c,g=AR.m,AR.n,AG.n
    assert a.block(0,0,r,c).eq(AR) and b.block(0,0,r,c).eq(BR)
    assert a.block(r+g,c+g,AL.m,AL.n).eq(AL) and b.block(r+g,c+g,BL.m,BL.n).eq(BL)
    for z in [a,b]:
        assert z.block(r,0,g+AL.m,c).zero()
        assert z.block(r+g,c,AL.m,g).zero()
    ug,vg=regsplit(a.block(r,c,g,g),b.block(r,c,g,g),F0,J0)
    u0=u0.mm(diag(f,[eye(f,c),ug,eye(f,AL.n)]))
    v0=v0.mm(diag(f,[eye(f,r),vg,eye(f,AL.m)]))
    a,b=v0.inv().mm(A).mm(u0),v0.inv().mm(B).mm(u0)
    assert a.block(r,c,g,g).eq(AG) and b.block(r,c,g,g).eq(BG)
    crg=a.block(0,c,r,g);drg=b.block(0,c,r,g)
    cgl=a.block(r,c+g,g,AL.n);dgl=b.block(r,c+g,g,AL.n)
    Xs=[];Ys=[];XT=[];YT=[];k=0
    for a0,b0,forward in [(F0,eye(f,F0.n),True),(eye(f,J0.n),J0,False)]:
        z=a0.n
        x,y=scan_solve(es,a0,b0,crg.block(0,k,r,z).neg(),drg.block(0,k,r,z).neg(),forward)
        xt,yt=scan_solve(hs,a0.T(),b0.T(),cgl.block(k,0,z,AL.n).T(),dgl.block(k,0,z,AL.n).T(),forward)
        Xs.append(x);Ys.append(y);XT.append(yt.T());YT.append(xt.T())
        k+=z
    xrg,yrg=hor(*Xs),hor(*Ys);xgl,ygl=vert(*XT),vert(*YT)
    assert AG.mm(xgl).minus(ygl.mm(AL)).eq(cgl.neg())
    assert BG.mm(xgl).minus(ygl.mm(BL)).eq(dgl.neg())
    C['regular_left_equation_cells']+=2*g*AL.n
    c0=a.block(0,c+g,r,AL.n).plus(crg.mm(xgl)).neg()
    d0=b.block(0,c+g,r,AL.n).plus(drg.mm(xgl)).neg()
    xrl,yrl=grid(es,hs,c0,d0)
    Q,L=eye(f,n),eye(f,m)
    Q.put(0,c,xrg);Q.put(c,c+g,xgl);Q.put(0,c+g,xrl)
    L.put(0,r,yrg);L.put(r,r+g,ygl);L.put(0,r+g,yrl)
    U,V=u0.mm(Q),v0.mm(L)
    assert U.rank()==n and V.rank()==m
    assert A.mm(U).eq(V.mm(AC)) and B.mm(U).eq(V.mm(BC))
    assert V.inv().mm(A).mm(U).eq(AC) and V.inv().mm(B).mm(U).eq(BC)
    C['strict_identity_cells']+=2*m*n
    C['inverse_change_cells']+=m*m+n*n
    C['fixtures']+=1
    if m<n:C['wide']+=1
    if m>n:C['tall']+=1
    if m==n:C['square']+=1
    if not g:C['entirely_singular']+=1
    if not es and not hs:C['regular_only']+=1

def main():
    for p in [2,3,5,101]:
        f=Field(p)
        one(f,[0,0,1,2,2],[0,1,3],[[0],[f.ne[1]]],[1,2])
        one(f,[0,1],[0,0,0,1,1,3],[[RNG.randrange(p) for _ in range(3)]],[1])
        one(f,[],[],[[f.ne[t]] for t in range(min(p,5))],[2])
        one(f,[],[],[],[1,2,3])
        one(f,[],[],[[0,0,1],[f.ne[1]]],[])
        one(f,[0,1,2],[0,1,1],[],[])
        one(f,[0,0],[],[],[])
        one(f,[],[0,0,0],[],[])
        one(f,[],[],[],[])
        for trial in range(20):
            es=[RNG.randrange(4) for _ in range(RNG.randrange(5))]
            hs=[RNG.randrange(4) for _ in range(RNG.randrange(5))]
            fs=[[RNG.randrange(p) for _ in range(RNG.randrange(1,4))] for _ in range(RNG.randrange(3))]
            js=[RNG.randrange(1,4) for _ in range(RNG.randrange(3))]
            one(f,es,hs,fs,js)
    assert all(C[k]>0 for k in ['strictly_extension_shifts','padded_dummy_directions','wide','tall','square','entirely_singular','regular_only'])
    print(json.dumps({'status':'PASS','counts':dict(sorted(C.items())), 'fields':[2,3,5,101], 'seed':327419092, 'scope':'Exact constant extraction/splitting/purification; synthetic minimal polynomial bases and test-only regular similarities; no speed or external primitive implementation claim.'},indent=2,sort_keys=True))
if __name__=='__main__':main()
