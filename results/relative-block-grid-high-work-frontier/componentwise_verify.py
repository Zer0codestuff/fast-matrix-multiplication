from fractions import Fraction as F
import itertools, json, random
R=random.Random(24121518)
def rank(M):
    M=[list(map(F,row)) for row in M]; i=0
    if not M:return 0
    for j in range(len(M[0])):
        p=next((k for k in range(i,len(M)) if M[k][j]),None)
        if p is None:continue
        M[i],M[p]=M[p],M[i]; x=M[i][j]; M[i]=[y/x for y in M[i]]
        for k in range(i+1,len(M)):
            z=M[k][j]; M[k]=[u-z*v for u,v in zip(M[k],M[i])]
        i+=1
        if i==len(M):break
    return i
def poly_mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def evalp(p,x):return sum(a*x**i for i,a in enumerate(p))
root_count=0
for roots in itertools.product(range(-3,4),repeat=3):
    pol=[F(1)]
    for r in roots:pol=poly_mul(pol,[-F(r),F(1)])
    for x in (F(1,8),F(3,4),F(5,4),F(2),F(4)):
        maxmon=max(abs(a*x**i) for i,a in enumerate(pol))
        prod=F(1)
        for r in roots:prod*=max(x,abs(r))
        assert maxmon<=8*prod
        assert evalp(pol,x)==(x-roots[0])*(x-roots[1])*(x-roots[2])
        for gap in (F(1,2),F(1,4)):
            if abs(evalp(pol,x))<gap**3*maxmon/8:
                assert any(abs(x-r)<gap*max(x,abs(r)) for r in roots)
            root_count+=1
span_count=0
for d in range(2,7):
    for _ in range(150):
        ops=[]; piv=[]
        while len(piv)<d:
            v=[R.randrange(-2,3) for _ in range(d)]
            if rank(piv+[v])>len(piv):piv.append(v)
            ops.append(v)
        assert rank(piv)==rank(ops)==d
        for i in range(d):
            for _ in range(3):
                weights=[R.randrange(-3,4) for x in piv[:i]]
                v=[sum(w*x[j] for w,x in zip(weights,piv[:i])) for j in range(d)]
                assert rank(piv[:i]+[v])==i
                span_count+=1
tri_count=0
for d in range(2,8):
    for _ in range(100):
        M=[[F(R.choice((-1,1))*R.randint(1,3)) if i==j else
            F(R.randint(-2,2), 64**(d+4)) if j>i else
            F(R.randint(-2,2)*64) for j in range(d)] for i in range(d)]
        assert rank(M)==d
        tri_count+=1
# Exact affine chart (single pivot, two tail coordinates) in x,y dual algebra.
def add(a,b):
    return [x+y for x,y in zip(a,b)]
def mul(a,b):
    return [a[0]*b[0], a[0]*b[1]+a[1]*b[0],
            a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]]
def c(x):return [F(x),F(0),F(0),F(0)]
chart_count=0
for _ in range(1000):
    B=[F(R.randint(1,4))]+[F(R.randint(-3,3)) for i in range(2)]
    S=[1/B[0],F(0),F(0)]
    U=[F(0)]+[F(R.randint(-3,3)) for i in range(2)]
    X=[F(0)]+[F(R.randint(-3,3)) for i in range(2)]
    Y=[F(0)]+[F(R.randint(-3,3)) for i in range(2)]
    U[0]=-sum(U[i]*B[i] for i in (1,2))/B[0]
    X[0]=-sum(X[i]*B[i] for i in (1,2))/B[0]
    t=F(1,R.randint(1,5)); Z=F(R.randint(-3,3))
    dotUY=sum(u*y for u,y in zip(U,Y))
    A=[[t*U[i]+t*t*Z*S[i],t*X[i],-t*t*dotUY*S[i],F(0)] for i in range(3)]
    BV=[[B[i],F(0),t*Y[i],F(0)] for i in range(3)]
    C=c(0)
    for a,b in zip(A,BV): C=add(C,mul(a,b))
    # Correct probe B shift is t*yY', so A correction t^2 X0 yY'.
    assert C==[t*t*Z,F(0),F(0),t*t*sum(x*y for x,y in zip(X,Y))]
    chart_count+=1
contact_count=0
for a in (F(i,120) for i in range(0,60)):
    t0=max(F(1),2*a/(1-a))
    t=(t0+2)/2
    d=1-t*t/4;e=1+t/2
    assert 0<d<1
    assert d+e>2+a*d
    assert d+e==2+t/2-t*t/4
    assert (1-a)*d+t/2>1
    contact_count+=1
# Private readout matrices have their own output coordinate, shared gate terms
# may propagate to every coordinate; rank of each fresh local bilinear contribution.
ledger_count=0
for D in range(2,7):
    for _ in range(120):
        h=R.randint(1,5);w=R.randint(1,4)
        src=[([R.randint(-3,3) for _ in range(D)],[R.randint(-3,3) for _ in range(D)]) for j in range(h)]
        dec=[[R.randint(-2,2) for _ in range(h)] for i in range(D)]
        for i in range(D):
            priv=[([R.randint(-3,3) for _ in range(D)],[R.randint(-3,3) for _ in range(D)]) for j in range(w)]
            E=[[sum(u[r]*v[c] for u,v in priv) for c in range(D)] for r in range(D)]
            H=[[sum(dec[i][j]*src[j][0][r]*src[j][1][c] for j in range(h)) for c in range(D)] for r in range(D)]
            assert rank(E)<=w and rank(H)<=h
            ledger_count+=1
print(json.dumps(dict(root_factor_controls=root_count,span_controls=span_count,determinant_controls=tri_count,affine_probe_controls=chart_count,contact_inequalities=contact_count,local_rank_controls=ledger_count),sort_keys=True,indent=2))
