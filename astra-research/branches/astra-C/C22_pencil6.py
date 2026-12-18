"""Independent exact splitting of the five-term 2×b×c pencil after a failed C17 bridge."""
from fractions import Fraction as F
from itertools import product
import sympy as sp
from lita_triangle_bridge import null,tensor
from lita_exact_block_rank import normalize
from lita_pencil3 import lift
from lita_pencil4 import chart_mat

def asF(x):return F(int(x.numerator),int(x.denominator))

def spM(F0):return sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in row] for row in F0])

def qsolve(T):
    """Complete rational rank-one-span test; sample generic and every rational exceptional direction."""
    a,b,c=len(T),len(T[0]),len(T[0][0]);assert a==2
    X=sp.Matrix([[T[i][j][k] for i in range(2) for k in range(c)] for j in range(b)])
    assert X.rank()==b
    Z=X.nullspace();C=[];basis=[]
    lmb=sp.Symbol('lambda');M=sp.Matrix([[h[k]+lmb*h[c+k] for k in range(c)] for h in Z])
    if not Z:M=sp.zeros(0,c)
    _,J=M.rref();_,I=M[:,list(J)].T.rref();assert len(J)==len(I)
    minor=sp.factor(M.extract(I,J).det()) if J else sp.Integer(1)
    # Cramer's rule with this pivot minor gives a polynomial null-space basis.
    # Each signature u⊗v has degree at most len(J)+1, including its factor lambda.
    # len(J)+2 distinct nonexceptional values span it on the whole open set.
    roots=sorted(sp.polys.polytools.ground_roots(minor,lmb));gen=[];counter=0
    while len(gen)<len(J)+2:
        if minor.subs(lmb,counter)!=0:gen.append(counter)
        counter+=1
    S=[(sp.Integer(1),k) for k in gen+roots]+[(sp.Integer(0),sp.Integer(1))]
    for u in S:
        rows=[[u[0]*h[k]+u[1]*h[c+k] for k in range(c)] for h in Z]
        W=sp.zeros(0,c) if not rows else sp.Matrix(rows)
        for v in W.nullspace():
            sig=[x*y for x in u for y in v];H=sp.Matrix([*C,sig]);
            if H.rank()>len(C):
                C.append(sig);basis.append((u,v))
                if len(C)==b:
                    V=H.T.gauss_jordan_solve(X.T)[0]
                    return [(list(map(asF,u)),list(map(asF,V.row(i))),list(map(asF,v))) for i,(u,v) in enumerate(basis)]
    return None

def decomp(M):
    ev=M.eigenvects();base=[];vals=[]
    for v,m,space in ev:
        if not v.is_Rational:return None
        base.extend(space);vals.extend([v]*len(space))
    if len(base)!=M.rows:return None
    V=sp.Matrix.hstack(*base)
    if V.det()==0:return None
    return vals,V

def cyclic_perturb(X):
    n=X.rows;I=sp.eye(n);U=None
    seeds=[I[:,j] for j in range(n)]+[sp.Matrix(v) for v in product(range(2),repeat=n) if any(v)]
    for v in seeds:
        columns=[v]
        for j in range(n-1):columns.append(X*columns[-1])
        G=sp.Matrix.hstack(*columns)
        if G.det():U=G;break
    if U is None:return None
    F0=U.inv()*X*U;z=sp.Symbol('z');poly=sp.Poly(sp.prod(z-j for j in range(n)),z)
    F1=F0.copy()
    for i in range(n):F1[i,n-1]=-poly.nth(i)
    res=U*F1*U.inv();assert (X-res).rank()<=1
    return res

def factor_col(A):
    a=next(((i,j) for i in range(A.rows) for j in range(A.cols) if A[i,j]),None)
    if a is None:return
    i,j=a;u=A[:,j];v=A[i,:]/A[i,j];assert u*v==A
    return list(map(asF,u)),list(map(asF,v))

def regular(T):
    M,N=map(spM,T);n=M.rows;assert n==M.cols
    for a0 in range(n+1):
        A=M+a0*N
        if A.det():break
    else:return None,'singular'
    X=A.inv()*N;target=decomp(X);result=[]
    if target is None and n<=4:
        R=cyclic_perturb(X);
        if R is None:return None,'not_cyclic'
        d=decomp(R);assert d is not None
        z=factor_col(A*(X-R));
        if z:result.append(([F(-a0),F(1)],*z))
        target=d
    if target is None:return None,'nonsplit'
    vals,V=target;W=V.inv();U=A*V
    for j,k in enumerate(vals):result.append(([F(1)-a0*asF(k),asF(k)],list(map(asF,U[:,j])),list(map(asF,W[j,:]))))
    return result,'split_pencil'

def run_pencil(D):
    t,B=chart_mat(None,D);a,b,c=[len(z) for z in B]
    dims=(a,b,c)
    if not(a==2 and max(b,c)<=5):return None,dims,'outside'
    if b==c:V,status=regular(t)
    else:
        if b>c:V=qsolve(t)
        else:
            G=[[list(z) for z in zip(*M)] for M in t];V0=qsolve(G);V=None if V0 is None else [(x,z,y) for x,y,z in V0]
        status='span' if V else 'rankone_span_Q_proper'
    if V is None:return None,dims,status
    assert len(V)<=5
    for i,j,k in product(range(a),range(b),range(c)):
        assert t[i][j][k]==sum(x[i]*y[j]*z[k] for x,y,z in V)
    result=[]
    for v in V:
        q=[lift(b,w) for b,w in zip(B,v)];w=F(1)
        for x,y in q:w*=y
        if w:result.append((w,*[x for x,y in q]))
    assert tensor(result)==tensor(D)
    return result,dims,status
