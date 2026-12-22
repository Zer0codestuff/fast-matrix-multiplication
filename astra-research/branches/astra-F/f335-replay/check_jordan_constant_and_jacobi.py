from fractions import Fraction as Q
from itertools import product
from decimal import Decimal as D, localcontext
import json

def add(A,B,c=Q(1)):
    Z=[Q()]*max(len(A),len(B))
    for j,x in enumerate(A):Z[j]+=x
    for j,x in enumerate(B):Z[j]+=c*x
    while len(Z)>1 and not Z[-1]:Z.pop()
    return Z
def mul(A,B):
    Z=[Q()]*(len(A)+len(B)-1)
    for i,j in product(range(len(A)),range(len(B))):Z[i+j]+=A[i]*B[j]
    return Z
def ev(v,x):
    y=Q()
    for c in v[::-1]:y=y*x+c
    return y
def prod(seq):
    z=Q(1)
    for v in seq:z*=v
    return z
def monic(nodes):
    z=[Q(1)]
    for x in nodes:z=mul(z,[-x,Q(1)])
    return z
def jacobi(nodes):
    d=len(nodes)
    p=[prod(x-y for y in nodes if y!=x)for x in nodes]
    q=1/sum(1/abs(x)for x in p)
    w=[q/abs(x)for x in p]
    def inner(A,B):return sum(u*ev(A,x)*ev(B,x)for u,x in zip(w,nodes))
    pol=[];n2=[]
    for j in range(d):
        Z=[Q()]*j+[Q(1)]
        for V,v in zip(pol,n2):Z=add(Z,V,-inner(Z,V)/v)
        pol.append(Z);n2.append(inner(Z,Z))
    assert n2[-1]==q*q and n2[0]==1
    diag=[inner(mul([0,1],p),p)/n for p,n in zip(pol,n2)]
    ar=[n2[i+1]/n2[i]for i in range(d-1)]
    assert sum(x*x for x in diag)+2*sum(ar)==sum(x*x for x in nodes)
    assert prod(ar)==q*q
    S=sum(x*x for x in nodes)
    assert min(abs(x)for x in p)**2 <= d*d*(S/(2*(d-1)))**(d-1)
    assert all(ev(pol[-1],x)==(q if v>0 else -q)for x,v in zip(nodes,p))
    return dict(d=d,checks=d*(d+3),norm_last=str(n2[-1]))

def mm(A,B):
    return [[sum(a*b for a,b in zip(u,v))for v in zip(*B)]for u in A]
def frob2(A):return sum(x*x for row in A for x in row)
def companion_leading(nodes):
    d=len(nodes);S=sum(x*x for x in nodes);assert sum(nodes)==0
    # Rational proxy c for C=sqrt(2d-3). Set trace budget consistently
    # using the nodes' actual sum of squares; the rational proxy tends to C.
    c=S/2
    assert (c*c-(2*d-3))**2<Q(1,2**60)
    # First d-2 subdiagonal parameters 2/c, last selected by the trace identity.
    Δ=[[Q(1)],[Q(0),Q(1)]]
    for j in range(2,d):
        Δ.append(add(mul([0,1],Δ[-1]),Δ[-2],-Q(2,c)))
    R=add(mul([0,1],Δ[-1]),monic(nodes),-Q(1))
    row=[Q()]*d
    for j in range(d-1,-1,-1):
        l=R[j]if j<len(R)else 0;row[j]=l
        R=add(R,Δ[j],-l)
    assert R==[Q(0)] and row[-1]==0
    assert row[-2]==c-Q(2*(d-2),c)
    L=[[Q(int(j==i+1))+(Q(2,c)if i==j+1 else 0)for j in range(d)]for i in range(d-1)]+[row]
    I=[[Q(int(i==j))for j in range(d)]for i in range(d)]
    J=[[Q(int(j==i+1))for j in range(d)]for i in range(d)]
    E0=[[-Q(int(i==j+2),c)for j in range(d)]for i in range(d)]
    E1=[[ L[i][j]*int(i==j+1)+sum(x*y for x,y in zip(J[i],z))for j,z in enumerate(zip(*E0))]for i in range(d)]
    assert (frob2(E0)+frob2(E1)-1)**2<Q(1,2**50)
    outs=[]
    for t in (Q(1,16),Q(1,128)):
        K=[[L[i][j]*t**(1+i-j)for j in range(d)]for i in range(d)]
        M0=[[I[i][j]+t*t*E0[i][j]for j in range(d)]for i in range(d)]
        M1=mm(K,M0)
        f2=frob2([[M1[i][j]-J[i][j]for j in range(d)]for i in range(d)])+t**4*frob2(E0)
        assert Q(9,10)<f2/t**4<Q(11,10)
        U=[];Qrow=[]
        for a in nodes:
            # The general eigenvector is solved independent of first subdiag.
            v=[Q(1)]
            for j in range(d-1):
                v.append((t*a*v[j]-sum(K[j][i]*v[i]for i in range(j+1)))/K[j][j+1])
            assert [sum(x*y for x,y in zip(row,v))for row in K]==[t*a*x for x in v]
            U.append(v)
        outs.append(float(f2/t**4)**.5)
    M=min(abs(prod(x-y for y in nodes if y!=x))for x in nodes)
    return dict(d=d,relative_bias=outs,limit_amplitude_constant=float(1/M))

def nodes(d):
    with localcontext() as C:
        C.prec=70
        S=2*D(2*d-3).sqrt()
        if d==2:v=[-(S/2).sqrt(),(S/2).sqrt()]
        if d==3:v=[-(S/2).sqrt(),D(0),(S/2).sqrt()]
        if d==4:
            b=(S/12).sqrt();a=(5*S/12).sqrt();v=[-a,-b,b,a]
        if d==5:
            b=(S/6).sqrt();a=(S/3).sqrt();v=[-a,-b,D(0),b,a]
        return [Q(x)for x in v]
J=[jacobi([Q(i*i+2*i+1,19)for i in range(d)])for d in range(2,10)]
C=[companion_leading(nodes(d))for d in range(2,6)]
print(json.dumps(dict(status='PASS',Jacobi=J,optimal_small_d=C),indent=2))
