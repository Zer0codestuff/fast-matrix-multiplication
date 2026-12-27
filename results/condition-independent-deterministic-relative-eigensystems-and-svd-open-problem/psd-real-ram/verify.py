"""Actual Gaussian-rational physical split checks."""
from sympy.polys.domains import QQ_I as K, QQ
import json
def z(x=0): return K(QQ(x),0)
def cj(x): return K(x.x,-x.y)
def rr(x):
    assert not x.y
    return x.x
def sq(x): return rr(x*cj(x))
def eye(n): return [[z(int(i==j)) for j in range(n)]for i in range(n)]
def dg(a): return [[z(a[i]) if i==j else z() for j in range(len(a))]for i in range(len(a))]
def star(A): return [list(map(cj,c)) for c in zip(*A)]
def add(A,B): return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A): return [[z(c)*x for x in a] for a in A]
def sub(A,B): return add(A,sc(-1,B))
def mul(A,B): return [[sum((x*y for x,y in zip(a,b)),z())for b in zip(*B)]for a in A]
def zero(A): return all(not x for a in A for x in a)
def tr(A): return sum((A[i][i] for i in range(len(A))),z())
def inv(A):
    n=len(A); T=[a[:]+b[:] for a,b in zip(A,eye(n))]
    for j in range(n):
        p=next(i for i in range(j,n) if T[i][j]); T[j],T[p]=T[p],T[j]
        v=T[j][j]; T[j]=[x/v for x in T[j]]
        for i in range(n):
            if i!=j:
                v=T[i][j]; T[i]=[x-v*y for x,y in zip(T[i],T[j])]
    return [a[n:] for a in T]
def psd(A):
    assert A==star(A); A=[a[:] for a in A]; n=len(A)
    for k in range(n):
        d=rr(A[k][k]); assert d>=0
        if not d: assert all(not A[i][k] for i in range(k+1,n))
        else:
            for i in range(k+1,n):
                for j in range(k+1,n): A[i][j]-=A[i][k]*A[k][j]/z(d)
    return True
def rot(n,i,j,t,phase):
    G=eye(n); c=z((1-t*t)/(1+t*t)); s=z(2*t/(1+t*t))
    G[i][i]=G[j][j]=c; G[i][j]=-s*cj(phase); G[j][i]=s*phase
    assert mul(star(G),G)==eye(n); return G
def select(A,ix): return [[a[i] for i in ix] for a in A]
def proj(B,n):
    if not B[0]: return sc(0,eye(n))
    return mul(mul(B,inv(mul(star(B),B))),star(B))
def gap(vals,a,b):
    v=[a]+sorted(x for x in vals if a<x<b)+[b]
    i=max(range(len(v)-1),key=lambda j:v[j+1]-v[j]); return (v[i]+v[i+1])/2
def coeffs(vals):
    e=[QQ.one]+[QQ.zero]*len(vals)
    for v in vals:
        for i in reversed(range(1,len(e))):e[i]+=v*e[i-1]
    return e
def actual_coeffs(H):
    n=len(H); e=[QQ.one]; A=eye(n); ts=[]
    for j in range(1,n+1):
        A=mul(A,H); ts.append(rr(tr(A)))
        e.append(sum(((-1)**(k-1)*e[j-k]*ts[k-1] for k in range(1,j+1)),QQ.zero)/j)
    return e
cases=[[2**80,2**30,3,1,QQ(1,2),QQ(1,2**60)],[2**80,1,1,1,QQ(1,2**80)],
       [2**80,2**60,2**40,2**20],[1,1,1,1],[3,2,1],[2**150,QQ(1,2**150)],
       [2**120,2**100,2**80,3,2],[1,QQ(1,2**30),QQ(1,2**80),QQ(1,2**120)]]
counts={x:0 for x in ['physical_coefficient','threshold','bank_perpendicular','graph_cross','complement_metric','pinching','null_support','extreme_scale']}
delta=QQ(1,10000)
for case in cases:
    a=list(map(QQ,case)); n=len(a); j=n//2+1; e=coeffs(a); mu=e[j]/e[j-1]
    assert a[j-1]/j<=mu<=(n-j+1)*a[j-1]
    for cf in [0,1]:
        phase=K(QQ(3,5),QQ(4,5)) if cf else z(1)
        O=eye(n); V=eye(n)
        for i in range(n-1):
            O=mul(O,rot(n,i,i+1,QQ(i+1,i+5),phase))
            V=mul(V,rot(n,i,i+1,QQ(1,2**58),phase))
        H=mul(mul(O,dg(a)),star(O)); Hinv=mul(mul(O,dg([1/x for x in a])),star(O))
        assert actual_coeffs(H)==e; counts['physical_coefficient']+=n
        F=mul(H,inv(add(H,sc(mu,eye(n))))); assert F==mul(mul(O,dg([x/(x+mu) for x in a])),star(O))
        Z=mul(O,V); Ft=mul(mul(star(Z),F),Z); d=[rr(Ft[i][i]) for i in range(n)]
        nu=delta/(2**20*n**3)
        assert sum((sq(Ft[i][l]) for i in range(n)for l in range(n) if i!=l),QQ.zero)<=nu**2
        g=gap(d,QQ(1,32*n+1),QQ(1,16*n+1)); h=gap(d,QQ(16*n,16*n+1),QQ(32*n,32*n+1))
        low,high=mu*g/(1-g),mu*h/(1-h)
        ixlo=[i for i in range(n)if d[i]<g]; ixhi=[i for i in range(n)if d[i]>h]
        assert len(ixlo)==sum(x<low for x in a)<=n//2
        assert len(ixhi)==sum(x>high for x in a)<=n//2
        assert min([abs(x-g) for x in d]+[abs(x-h) for x in d])>=QQ(1,200*n*(n+1))
        counts['threshold']+=2*n
        B=mul(H,select(Z,ixhi)); C=mul(Hinv,select(Z,ixlo))
        P=proj(B,n); L=proj(C,n)
        assert zero(mul(P,L)); assert mul(P,P)==P and mul(L,L)==L
        if ixhi and ixlo: assert zero(mul(star(B),C))
        counts['bank_perpendicular']+=n*n
        I=eye(n); M=sub(sub(I,P),L); assert mul(M,M)==M
        for X,cut,side in [(P,high,1),(L,low,-1)]:
            Y=sub(I,X); HX=mul(mul(X,H),X); HY=mul(mul(Y,H),Y)
            cross=add(mul(mul(X,H),Y),mul(mul(Y,H),X))
            for s in [-1,1]: assert psd(add(sc(2*delta,add(HX,HY)),sc(s,cross)))
            counts['graph_cross']+=2*n*n
            if side==1: assert psd(sub(sc((1+delta**2)*cut,Y),HY))
            else: assert psd(sub(HY,sc(cut/(1+delta**2),Y)))
            counts['complement_metric']+=n*n
        HM=mul(mul(M,H),M)
        assert psd(sub(HM,sc(mu/(64*n),M))) and psd(sub(sc(64*n*mu,M),HM))
        counts['complement_metric']+=2*n*n
        pin=add(add(mul(mul(P,H),P),mul(mul(L,H),L)),HM)
        assert psd(sub(H,sc(1-8*delta,pin)))
        assert psd(sub(sc(1+8*delta,pin),H)); counts['pinching']+=2*n*n
        ar=a[:n-1]+[QQ.zero]; Hr=mul(mul(O,dg(ar)),star(O))
        N=proj(select(O,[n-1]),n); assert zero(mul(Hr,N)) and psd(Hr)
        assert mul(sub(I,N),Hr)==Hr; counts['null_support']+=n*n
        if a[0]/a[-1]>=2**80: counts['extreme_scale']+=1
for n in range(2,10):
    for a0 in range(1,8):
        aa=sorted([QQ((a0+i)**2,2**i) for i in range(n)],reverse=True); e=coeffs(aa)
        for j in range(2,n+1):
            assert aa[j-1]/j<=e[j]/e[j-1]<=(n-j+1)*aa[j-1]; counts['physical_coefficient']+=1
print(json.dumps({'status':'PASS','cases':len(cases)*2,'counts':counts},sort_keys=True,indent=2))
