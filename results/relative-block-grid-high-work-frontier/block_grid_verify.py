from fractions import Fraction as F
import itertools, json, random
R=random.Random(24121537)
# Conditional small-ball proof, all possible x,y in a fixed bounded alphabet.
nb=0
for L in (2,3,4,5,7):
    for t,a,b,d in itertools.product(range(-3,4),repeat=4):
        if not t: continue
        bad=sum(4*abs(t*x*y+a*x+b*y+d)<abs(t)
                for x in range(1,L+1) for y in range(1,L+1))
        assert bad<=2*L
        for y in range(1,L+1):
            if 2*abs(t*y+a)>=abs(t):
                assert sum(4*abs(t*x*y+a*x+b*y+d)<abs(t) for x in range(1,L+1))<=1
        nb+=1
# Exact irregular grouping, including zero blocks, find common anchors.
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def partition(n,r):
    a=list(range(n));R.shuffle(a); out=[[] for i in range(r)]
    for i,x in enumerate(a):out[i%r].append(x)
    return out
cases=cells=zero=0
for _ in range(300):
    m,k,l=[R.randint(1,6) for i in range(3)]
    nr,nc=R.randint(1,m),R.randint(1,l)
    I,J=partition(m,nr),partition(l,nc)
    A=[[R.randint(-3,3) for j in range(k)] for i in range(m)]
    B=[[R.randint(-3,3) for j in range(l)] for i in range(k)]
    T=mm(A,B)
    L=4*nr*nc+1
    Max=[[max(abs(T[i][j]) for i in g for j in h) for h in J] for g in I]
    for attempt in range(1000):
        P=[[R.randint(1,L) if i in g else 0 for i in range(m)] for g in I]
        Q=[[R.randint(1,L) if j in h else 0 for h in J] for j in range(l)]
        Z=mm(mm(P,A),mm(B,Q))
        assert Z==mm(mm(P,T),Q)
        if all(4*abs(z)>=zmax for zr,mr in zip(Z,Max) for z,zmax in zip(zr,mr)):
            break
    else: raise AssertionError
    for a,g in enumerate(I):
        for b,h in enumerate(J):
            z=Z[a][b]; M=Max[a][b]
            assert abs(z)<=L*L*len(g)*len(h)*M
            if M==0:
                assert z==0
                zero+=1; continue
            assert z
            # Max-norm epsilon=1/10; rational grid with explicit worst-case step.
            delta=F(1,10*L*L*len(g)*len(h))
            for i in g:
                for j in h:
                    r=F(T[i][j],z)
                    assert -4<=r<=4
                    ghat=(r//delta)*delta
                    assert abs(ghat-r)<=delta
                    assert abs(ghat*z-T[i][j])<=F(1,10)*M
                    cells+=1
    cases+=1
crop=0
for R0,C0,k in itertools.product(range(1,41),range(1,41),range(2,41)):
    if k<min(R0,C0):continue
    small=min(R0,C0)
    Cp=min(small,max(1,k//2));kp=k-Cp
    assert 2*kp>=k and 3*Cp>=small
    assert ((k+kp-1)//kp)*((small+Cp-1)//Cp)<=9
    crop+=1
# Dual-number monomial ratio: numerator and denominator may have arbitrary
# exponents, difference is one in left direction and one in right direction.
def mon(a,b):return [F(1),F(a),F(b),F(a*b)]
def mul(a,b):return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]]
monc=0
for u,v in itertools.product(range(21),repeat=2):
    # (1+x)^(u+1)(1+y)^(v+1) / ((1+x)^u(1+y)^v)
    assert mul(mon(u+1,v+1),mon(-u,-v))==[1,1,1,1]
    monc+=1
# Cropping representatives into blocks preserves the true sparse product.
rep=0
for _ in range(100):
    nr,nc,k=[R.randint(1,5) for i in range(3)]
    m=nr+R.randint(0,5);l=nc+R.randint(0,5)
    I,J=partition(m,nr),partition(l,nc)
    A0=[[R.randrange(-2,3) for i in range(k)] for j in range(nr)]
    B0=[[R.randrange(-2,3) for i in range(nc)] for j in range(k)]
    A=[[0]*k for i in range(m)];B=[[0]*l for i in range(k)]
    for a,g in enumerate(I):A[g[0]]=A0[a][:]
    for b,h in enumerate(J):
        for i in range(k):B[i][h[0]]=B0[i][b]
    T=mm(A,B);T0=mm(A0,B0)
    for a,g in enumerate(I):
        for b,h in enumerate(J):
            for i,j in itertools.product(g,h):
                assert T[i][j]==(T0[a][b] if i==g[0] and j==h[0] else 0)
                rep+=1
print(json.dumps(dict(bilinear_small_ball_controls=nb,anchor_cases=cases,ratio_cells=cells,zero_blocks=zero,crop_budget_controls=crop,outer_jet_controls=monc,representative_cells=rep),sort_keys=True,indent=2))
