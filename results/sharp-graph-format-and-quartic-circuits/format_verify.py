import json, itertools, math
from fractions import Fraction as F
from collections import defaultdict

Glo=F(123,100); Ghi=F(154,125); b0=F(7,6)
assert Glo**2 < F(144,95) < Ghi**2
x=F(193,245); ratio=F(297,245)
base=1+x+1/(4*x)+ratio*Ghi
assert base<F(18,5)
Ader=(1+6*Ghi)/7
Bder=1+1/b0+b0/4-Glo/b0
REV=(48*Ghi-13*F(33,25))/35
assert max(Ader,Bder,REV)<F(6,5)
for r in (F(0),F(1)):
    assert 1-F(8,25)**2+(1+r)*F(33,25)+Ghi<F(6,5)*(3+r)
    assert 1+(1+r)+Ghi<F(6,5)*(3+r)
assert F(54,25)<F(147,100)**2
assert F(4,3)<F(36,25)

# Exact fractional polytope vertices by intersecting six independent tight
# constraints among six nonnegativities and four degree constraints.
es=list(itertools.combinations(range(4),2)); constraints=[]
for j in range(6):constraints.append(([int(i==j) for i in range(6)],0))
for i in range(4):constraints.append(([int(i in e) for e in es],1))
def solve(rows):
    a=[[F(x) for x in l]+[F(b)] for l,b in rows]
    for j in range(6):
        piv=next((i for i in range(j,6) if a[i][j]),None)
        if piv is None:return
        a[j],a[piv]=a[piv],a[j];v=a[j][j];a[j]=[x/v for x in a[j]]
        for i in range(6):
            if i==j:continue
            v=a[i][j];a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    x=tuple(l[-1] for l in a)
    if min(x)<0 or any(sum(x[j] for j,e in enumerate(es) if i in e)>1 for i in range(4)):return
    return x
verts=set()
for rs in itertools.combinations(constraints,6):
    v=solve(rs)
    if v is not None:verts.add(v)
forms=defaultdict(int)
for v in verts:
    assert set(v)<={F(0),F(1,2),F(1)}
    if F(1,2) in v:
        assert v.count(F(1,2))==3 and v.count(F(1))==0
        forms['triangle']+=1
    else:
        forms['integral']+=1
assert len(verts)==1+6+3+4
# Triangle-vs-perfect-matching metric exact grid
metrics=0
for ds in itertools.product(range(1,4),repeat=6):
    d=dict(zip(es,ds)); D=lambda i,j:d[tuple(sorted((i,j)))]
    if not all(D(i,j)<=D(i,k)+D(k,j) for i,j,k in itertools.permutations(range(4),3)):continue
    M=max(D(0,1)+D(2,3),D(0,2)+D(1,3),D(0,3)+D(1,2))
    assert all(2*M>=sum(D(i,j) for i,j in itertools.combinations(A,2)) for A in itertools.combinations(range(4),3))
    metrics+=1

# Weighted-ball variance ratio algebraic controls
ball=0
for k in range(2,8):
    for shift in range(1,9):
        wi=[(i+shift)%7+1 for i in range(k)]
        p=[F(i,sum(wi)) for i in wi]
        r=[F((3*i+shift)%11+1,3) for i in range(k)]
        V=sum(p[i]*r[i]**2 for i in range(k))
        Z=sum(p[i]*r[i] for i in range(k))
        rhs=V+Z**2-2*sum(p[i]**2*r[i]**2 for i in range(k))
        assert rhs<=F(2*k-2,k)*V
        ball+=1
# Exact inequality checks for unequal threshold output: use squared
# comparison sqrt(2c²−m²)≤sqrt2 c, c≤1/3, and threshold nonnegative.
shapes=0; direct=0
for D in range(1,55):
    for C in range(D//3+1):
        for B in range(C,(D-C)//2+1):
            A=D-B-C; a,b,c=F(A,D),F(B,D),F(C,D)
            m=a-b
            if m>=c:
                assert a>=F(1,2) and 2*(b+c)<=1;direct+=1
            else:
                u=2*c*c-m*m
                assert u>=m*m>=0 and u<=2*c*c and c<=F(1,3)
                # (sqrt(u)+m)^2 +(sqrt(u)-m)^2 =4c²
                assert 2*(u+m*m)==4*c*c
                shapes+=1
# Exact signed weighted K4 pair-table identity with rank-two crossing piece:
# one internal opposite pair width a; retained opposite pair b; half-edge
# matching C replaced by two arbitrary local coefficient F(x,y,l),H(z,w,l).
coeffs=0
for da,db,dc,r in [(1,2,2,2),(2,1,2,3),(2,2,2,1),(2,2,1,2)]:
    A={(k,u,x): (k+2*u-3*x+1) for k in range(da) for u in range(db) for x in range(dc)}
    B={(k,v,y): (2*k-v+y-2) for k in range(da) for v in range(db) for y in range(dc)}
    C={(j,u,z): (j-2*u+z+3) for j in range(da) for u in range(db) for z in range(dc)}
    D={(j,v,w): (-j+v+2*w-1) for j in range(da) for v in range(db) for w in range(dc)}
    F0=lambda x,y,l: x-2*y+l+1
    H0=lambda z,w,l: z+w-2*l-1
    def val(k,j,u,v,x,y,z,w):
        return A[k,u,x]*B[k,v,y]*C[j,u,z]*D[j,v,w]*sum(F0(x,y,l)*H0(z,w,l) for l in range(r))
    args=list(itertools.product(range(da),range(da),range(db),range(db),range(dc),range(dc),range(dc),range(dc)))
    raw=sum(val(*z) for z in args)
    left=lambda u,v,l:sum(A[k,u,x]*B[k,v,y]*F0(x,y,l) for k,x,y in itertools.product(range(da),range(dc),range(dc)))
    right=lambda u,v,l:sum(C[j,u,z]*D[j,v,w]*H0(z,w,l) for j,z,w in itertools.product(range(da),range(dc),range(dc)))
    got=sum(left(u,v,l)*right(u,v,l) for u,v,l in itertools.product(range(db),range(db),range(r)))
    assert got==raw;coeffs+=len(args)
print(json.dumps(dict(status='PASS',base_rational=str(base),A_derivative_bound=str(Ader),B_derivative_bound=str(Bder),reverse_derivative_bound=str(REV),fractional_vertices=dict(forms),integer_metrics=metrics,ball_checks=ball,unequal_threshold_shapes=shapes,direct_shapes=direct,literal_terms=coeffs,quartic_upper_squared='54/25'),sort_keys=True,indent=2))
