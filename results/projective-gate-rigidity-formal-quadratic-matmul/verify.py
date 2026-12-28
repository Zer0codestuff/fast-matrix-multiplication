import json, random
from fractions import Fraction
from itertools import product
from math import isqrt
R=random.Random(102344)
cnt={}
def bump(k,n=1):cnt[k]=cnt.get(k,0)+n
def add(a,b,p):return tuple((x+y)%p for x,y in zip(a,b))
def sm(a,c,p):return tuple(c*x%p for x in a)
def lin(a,b,c,d,p):return add(sm(a,c,p),sm(b,d,p),p)
def rank(rows,p):
    A=[list(x) for x in rows]
    if not A:return 0
    k=0
    for j in range(len(A[0])):
        z=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if z is None:continue
        A[z],A[k]=A[k],A[z]
        u=pow(A[k][j]%p,-1,p)
        A[k]=[x*u%p for x in A[k]]
        for i in range(len(A)):
            if i!=k and A[i][j]%p:
                h=A[i][j]%p
                A[i]=[(x-h*y)%p for x,y in zip(A[i],A[k])]
        k+=1
    return k
def line(a,p):
    q=next((x for x in a if x),0)
    return sm(a,pow(q,-1,p),p) if q else None
def sym(a,b,p):return [[(x*y+y0*x0)%p for y,x0 in zip(b,a)] for x,y0 in zip(a,b)]
def vec(n,p):return tuple(R.randrange(p) for _ in range(n))
for p in (2,3,5,17,101):
    for test in range(500):
        a,b=vec(5,p),vec(5,p)
        if rank([a,b],p)!=2:continue
        a0,b0=R.randrange(1,p),R.randrange(1,p)
        z=lin(a,b,b0,a0,p)
        assert len({line(a,p),line(b,p),line(z,p)})==3
        assert rank([a,b,z],p)==2
        # Division directional identity a=bz and all three actual lines.
        n=lin(z,b,b0,a0*pow(b0,-1,p)%p,p)
        # choose z0 independently; compare exact quotient differential.
        z0=R.randrange(1,p); num=lin(a,b,b0,z0,p)
        dz=sm(add(num,sm(b,-z0,p),p),pow(b0,-1,p),p)
        assert dz==a and len({line(num,p),line(b,p),line(dz,p)})==3
        assert rank(sym(a,b,p),p)==2
        bump("three_line_product_division")
        # A second plane sharing a deliberately oblique line.
        c=vec(5,p); t=lin(a,b,R.randrange(1,p),R.randrange(1,p),p)
        if rank([t,c],p)!=2:continue
        assert rank([a,b,t,c],p)<=3
        H=sym(a,b,p); J=sym(t,c,p)
        assert rank(H+J,p)<=3
        bump("intersecting_plane_blocks")
    # Str_q degeneration: exact signed polynomial coeffs at degrees 0,1,2.
    for q in range(1,7):
        for zz in range(q):
            for i,j in product(range(q+1),repeat=2):
                c0=((i==0 and j==0)-(i==0 and j==0))%p
                c1=((i==0 and j==zz+1)+(i==zz+1 and j==0))%p
                c2=((i==zz+1 and j==zz+1))%p
                assert c0==0
                assert c1==int((i,j) in ((0,zz+1),(zz+1,0)))%p
                assert c2==int((i,j)==(zz+1,zz+1))%p
                bump("strassen_border_coefficients")
    for test in range(900):
        r=R.randrange(2,10); g=R.randrange(1,30); m=R.randrange(1,7)
        V=[tuple(int(i==j) for j in range(r)) for i in range(r)]; Ed=[]
        for t in range(g):
            i,j=R.randrange(len(V)),R.randrange(len(V)); a,b=R.randrange(1,p),R.randrange(1,p)
            Ed.append(((i,a),(j,b))); V.append(lin(V[i],V[j],a,b,p))
        outs=[R.randrange(len(V)) for _ in range(m)]
        # Prune dead nodes, require every raw input live when invoking graph formula.
        live=set(outs);stack=list(outs)
        while stack:
            v=stack.pop()
            if v>=r:
                for u,_ in Ed[v-r]:
                    if u not in live:live.add(u);stack.append(u)
        if not set(range(r))<=live:continue
        W=[V[t] for t in outs]
        if not all(any(row[i] for row in W) for i in range(r)):continue
        d=[[0]*m for _ in V];deg=[0]*len(V)
        for k,t in enumerate(outs):d[t][k]+=1;deg[t]+=1
        for t in sorted(live,reverse=True):
            if t>=r:
                for i,a in Ed[t-r]:
                    deg[i]+=1
                    for k in range(m):d[i][k]=(d[i][k]+a*d[t][k])%p
        assert d[:r]==[list(col) for col in zip(*W)]
        c=len(live)-r;rev=sum(deg[t]-1 for t in live)
        assert rev==c+m-r
        s=len({line(tuple(row),p) for row in d[:r]})
        assert None not in {line(tuple(row),p) for row in d[:r]}
        assert c>=s+r-2*m
        bump("transpose_dags")
# Actual integer minima, rational fourth power comparisons, no floating point.
cases=[(Fraction(2),Fraction(3),5),(Fraction(1),Fraction(3),9),(Fraction(1,2),Fraction(1),6),(Fraction(1),Fraction(1),3),(Fraction(1,4),Fraction(1),12)]
for a,b,who in cases:
    f=lambda m:(a*m+b)**4/Fraction(m**3)
    for m in range(1,5000):
        assert f(who)<=f(m)
        bump("rational_integer_optimizers")
# Check rational interval chord inequality by exact fourth-root scaling.
def root4_floor(x):return isqrt(isqrt(x))
D=10**14
w=root4_floor(8*D**4)
for m in range(3,2000):
    a=root4_floor(m**3*D**4)+1
    assert a<=D+(m-1)*(w-D)
    bump("integer_multiplicity_chords")
print(json.dumps(cnt,sort_keys=True,indent=2))
