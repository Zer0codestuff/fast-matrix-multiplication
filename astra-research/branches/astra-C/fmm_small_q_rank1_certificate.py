"""Exact certificate of C790; input is C788/C789 normal form, no searches."""
from itertools import combinations
import sympy as S

l,d,p,z=S.symbols('l d p z')
def E(i,j):
    M=S.zeros(3); M[i-1,j-1]=1; return M
D=E(1,1)-E(2,2)
P=E(1,1)+E(2,2)
h,k,x,y=E(1,3),E(3,1),E(2,3),E(3,2)
Xu,Xv=E(1,2),E(2,1)
external_cols=[0,1,2,5,6,7]  # no h or k as center

def build(rot,sign,chart,la=l,di=d,par=p,known=False):
    ell=la; dd=di
    m=-1/(2*dd**2)
    kap=(-1)**rot*(1+1/ell)/3
    b=1/(m*kap)
    prod=S.factor(((2 if not rot else -1)+sign)*kap-1)
    if chart==0:
        ub=par; vc=prod/par
    else:
        assert prod==0
        ub,vc=(0,par) if chart==1 else (par,0)
    dv=sign*dd/b
    ru=dd*D+ub*Xu
    rv=dv*D+vc*Xv
    raw=[S.Matrix([[2,b]])/3,S.Matrix([[-1,b]])/3,S.Matrix([[-1,-2*b]])/3]
    if rot:raw.reverse()
    H=m*sum((a.T*b for a,b in zip(raw,raw[1:]+raw[:1])),S.zeros(2))
    CG=S.Matrix([[S.trace(A*B) for B in [ru,rv]] for A in [ru,rv]])
    assert (H.inv()-CG-S.Matrix([[0,-1/ell],[1,0]])).applyfunc(S.factor)==S.zeros(2)
    # g0 values known from four cyclic cubic comparisons.
    gu=-dd+ell*b*kap**2
    gv=-dv-ell*kap**2
    left=[(x-ell*rv,-ell*gv),(y+ru,gu),(h,-ell*vc)]
    right=[(x+rv,gv),(y-ell*ru,-ell*gu),(k,-ell*ub)]
    if known:
        t0,u0,v0=S.symbols('t0 u0 v0')
        c_x,c_y,gfree=S.symbols('c_x c_y gfree')
        vals=S.solve([dd*t0+ub*u0-gu,dv*t0+vc*v0-gv],
                     [t0,u0] if ub else [t0,v0])
        gammas=[vals.get(t,gfree) for t in (t0,u0,v0)]
    else:
        gammas=[0,0,0];c_x=c_y=0
    center=[(P,ell),(x,0),(y,0),(h,-ell*vc),(k,-ell*ub)]+list(zip([D,Xu,Xv],gammas))
    def raw_values(A):
        v=S.Matrix([A[1,2]+S.trace(ru*A),A[2,1]+S.trace(rv*A)])
        c=(A[0,0]+A[1,1])/2
        return [(f*v)[0]+c for f in raw]
    def term(L,R,T,row,j):
        A,a=L; B,b=R; C,c=T
        u,v,w=map(raw_values,(A,B,C))
        rawP=m*sum(u[i]*v[(i+1)%3]*w[(i+2)%3] for i in range(3))
        def outer(A,B):return A[2,1]*B[1,2]
        q_ord=outer(A,B)*c+outer(B,C)*a+outer(C,A)*b
        q_raw=([0,0,0,c_x,c_y,0,0,0][j] if row==8 else 0)
        return S.factor(S.trace(A*B*C)-rawP-q_ord-q_raw)
    M=S.Matrix([[term(left[i],right[k],T,3*i+k,j) for j,T in enumerate(center)]
                for i in range(3) for k in range(3)])
    # Non-H central columns have unknown g0(r) only in row (1,0), never tested.
    # Row (2,2) has unknown centered Q cubic only in the two H columns.
    assert M[3,3] == S.factor((ell+1)*vc)
    assert M[3,4] == S.factor((ell+1)*ub)
    assert all(M[i,3]==M[i,4]==0 for i in [0,1,2,4,5,6,7])
    return M

def numerator_eqs(M,rows):
    for cols in combinations(external_cols,len(rows)):
        n=S.fraction(S.factor(M.extract(rows,cols).det(method='domain-ge')))[0]
        if n!=0:
            V=S.Poly(n,p)
            assert len(V.terms())==1  # p≠0; divide this individual monomial
            yield V.LC()

# Rows of size 4 give forced equations because row 3 has an independent H column.
# Rows of size 5 give forced equations directly, without using either H column.
A=[0,1,4,2]; B=[0,1,4,7]; C=[0,2,4,7,8]
pt=[d-S.Rational(1,2),l-2,z-S.Rational(1,3)]
pts=[d-S.Rational(1,2),z-S.Rational(1,3)]
configs=[
    (0,1,0,l,[A],[1]),
    (0,-1,0,l,[A],pt),
    (1,1,0,l,[A,B],[1]),
    (1,-1,0,l,[A,C],pt),
    (0,-1,1,S.Rational(1,2),[B],[1]),
    (0,-1,2,S.Rational(1,2),[A],[1]),
    (1,-1,1,S.Integer(2),[B],pts),
    (1,-1,2,S.Integer(2),[A],pts),
]
for rot,sgn,chart,ell,rowsets,expected in configs:
    M=build(rot,sgn,chart,ell)
    eqs=sum([list(numerator_eqs(M,rows)) for rows in rowsets],[])
    # z implements localization on d*l*(l+1).
    G=S.groebner(eqs+[1-z*d*ell*(ell+1)],*([d,l,z] if chart==0 else [d,z]),
                 order='grevlex',domain=S.QQ)
    assert list(G)==expected,((rot,sgn,chart),list(G),expected)
    print(rot,sgn,chart,len(eqs),list(G),flush=True)

# Normalize the one free nonzero exterior entry by conjugation on the H basis.
v=S.Rational(1,2)
M=build(0,-1,0,S.Integer(2),v,S.Integer(1))
C0,B0,A0=[S.Matrix(3,3,M[:,j]) for j in [0,1,2]]
Z=S.zeros(3)
K=A0.row_join(B0).row_join(Z).col_join((-C0).row_join(Z).row_join(B0)).col_join(Z.row_join(-C0).row_join(-A0))
assert K.det()==24
print("Koszul residual",K.det(),flush=True)
for chart,I,J,det in [
    (2,[0,1,2,3,8],[0,1,2,4,7],-8),
    (1,[0,1,3,7,8],[0,1,2,3,6],-4),
]:
    M=build(1,-1,chart,S.Integer(2),v,S.Integer(1),known=True)
    got=S.factor(M.extract(I,J).det())
    assert got==det,(chart,got)
    print("minor residual",chart,got,flush=True)
