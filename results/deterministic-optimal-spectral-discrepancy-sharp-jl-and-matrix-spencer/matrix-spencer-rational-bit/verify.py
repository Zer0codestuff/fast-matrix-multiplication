from fractions import Fraction as F
from math import isqrt
import json
import sympy as sp

counts={}
def test(name, ok):
    assert ok,name
    counts[name]=counts.get(name,0)+1
def q(a): return sp.Rational(a.numerator,a.denominator) if isinstance(a,F) else sp.Rational(a)
def fq(a): return F(int(sp.numer(a)),int(sp.denom(a)))
def diag(a): return sp.diag(*[q(x) for x in a])
def off(A): return A-sp.diag(*A.diagonal())
def fn2(A): return sum(t*t for t in A)
def psd(A):
    if A.rows==0:return True
    assert A==A.T
    # Exact LDL/Schur recursion, no approximate eigenvalue judgments.
    while A.rows:
        if any(A[i,i]<0 for i in range(A.rows)):return False
        for i in range(A.rows):
            if A[i,i]==0 and any(A[i,j]!=0 for j in range(A.rows)):return False
        k=next((i for i in range(A.rows) if A[i,i]>0),None)
        if k is None:return not any(A)
        ids=[i for i in range(A.rows) if i!=k]
        b=A.extract(ids,[k])
        A=A.extract(ids,ids)-b*b.T/A[k,k]
    return True
def orth(n,i,j,t):
    t=q(t)
    R=sp.eye(n)
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    R[i,i]=R[j,j]=c;R[j,i]=s;R[i,j]=-s
    return R
def grid(x,eta):
    f=fq(x)/eta
    return q(eta*((2*f.numerator+f.denominator)//(2*f.denominator)))
def down(A,eta):
    return A.applyfunc(lambda x:grid(x,eta))-q(A.rows*eta)*sp.eye(A.rows)
def sqrtdown(x,b):
    f=fq(x)
    return F(isqrt((f.numerator<<(2*b))//f.denominator),1<<b)

delta=F(1,8192)
eta=F(1,1<<35)
for seed in range(1,40):
    n=2+seed%5
    R=sp.eye(n)
    for i in range(n-1):
        R=R*orth(n,i,i+1,F((seed+i)%9-4,9))
    test('actual_rational_rotation_bank',R.T*R==sp.eye(n))
    k=1+seed%(n-1)
    d=n-k
    vals=[F(9,16)+F((i+seed)%7,40) for i in range(k)]+[delta*F(2+(i+seed)%3) for i in range(d)]
    A0=diag(vals)
    for i in range(k):
        for j in range(k,n):
            A0[i,j]=A0[j,i]=q(delta*F((seed+i+j)%3-1,200*n))
    A=R*A0*R.T
    # Initial physical active matrix, stored on a literal dyadic grid.
    S=down(A,eta)
    test('initial_downward_store',psd(A-S))
    test('initial_positive_floor',psd(S-q(delta)*sp.eye(n)))
    A1=R.T*S*R
    test('actual_offdiag_guard',fn2(off(A1))<=q((delta/100)**2))
    E=A1[:k,:k]
    K=A1[:k,k:]
    D0=A1[k:,k:]
    W=E-K*D0.inv()*K.T
    Wd=down(W,eta)
    U=R[:,:k]
    C2=U*Wd*U.T
    test('literal_support_rank_drop',C2.rank()==k)
    test('physical_schur_monotonicity',psd(S-C2))
    test('literal_retained_positive_floor',psd(Wd-q(3*delta)*sp.eye(k)))
    test('actual_dust_trace_price',sp.trace(S)-sp.trace(U*W*U.T)<q(5*delta*d))
    test('literal_storage_trace_price',sp.trace(W)-sp.trace(Wd)<=q(2*k*k*eta))
    test('all_new_support_columns',U.T*U==sp.eye(k))
    test('actual_schur_drop_identity',A1-sp.diag(W,sp.zeros(d))==sp.BlockMatrix([[K*D0.inv()*K.T,K],[K.T,D0]]).as_explicit())
    test('true_covariance_upper',psd(sp.eye(n)-C2))
    H=U*W*U.T
    test('literal_high_schur_guard',psd(H-q(F(55,100))*U*U.T))
    # Rational rank-one paid cut inside the exact active chart, then storage.
    a=F(1,1<<20)
    v=sp.eye(k)[:,0]
    W3=down(Wd-q(a)*v*v.T,eta)
    test('paid_chart_and_grid',psd(Wd-W3) and sp.trace(Wd-W3)>=q(a))
    test('paid_cut_literal_floor',psd(W3-q(delta)*sp.eye(k)))

# Jacobi largest-cell rotation on rational symmetric 2x2 submatrices:
# use stable half-angle formula and dyadic square-root bisection, not a
# symbolic exact rotation. In an independent larger physical matrix
# verify offdiagonal mass subtraction identity.
for seed in range(1,35):
    a=F(seed%11-5,16);d=F((seed*3)%13-6,16)
    b=F(seed%7+1,19)
    z=a-d
    # R=[c,-s;s,c] diagonalizes selected offdiag if tan2theta=2b/(a-d).
    sign=1 if z>=0 else -1
    r=sqrtdown(z*z+4*b*b,70)
    t=F(sign)*2*b/(abs(z)+r)
    p=t/(1+sqrtdown(1+t*t,70))
    p=fq(grid(q(p),F(1,1<<26)))
    R=orth(3,0,1,p)
    G=sp.Matrix([[q(a),q(b),q(F(seed%3,41))],[q(b),q(d),q(F(seed%5,37))],[q(F(seed%3,41)),q(F(seed%5,37)),q(F(1,7))]])
    G2=R.T*G*R
    test('actual_jacobi_rational_exact_ortho',R.T*R==sp.eye(3))
    test('actual_jacobi_selected_cell',abs(G2[0,1])<q(b/10))
    test('actual_jacobi_mass_identity',fn2(off(G))-fn2(off(G2))==2*(q(b*b)-G2[0,1]**2))
    test('actual_jacobi_decrease',fn2(off(G))-fn2(off(G2))>=q(b*b))

for n in range(5,11):
    for seed in range(1,8):
        R=sp.eye(n)
        for i in range(n-1):R=R*orth(n,i,i+1,F((i+seed)%9-4,13))
        # One frozen physical row, two separate constraints, arbitrary
        # exact rational high chart; build the actual nullspace.
        U=R[:,:n-1]
        x=sp.Matrix([q(F((i*seed)%7-3,13)) for i in range(n)])
        g=sp.Matrix([q(F((i*i+seed)%9-4,17)) for i in range(n)])
        eq=sp.Matrix.vstack(U[-1,:],x.T*U,g.T*U)
        basis=[U*w for w in eq.nullspace()]
        k=len(basis)
        if not k:continue
        orthbank=[]
        for j,w in enumerate(basis):
            if j:
                P=sp.Matrix.hstack(*basis[:j])
                w=w-P*(P.T*P).inv()*P.T*w
            orthbank.append(w)
        b=[]
        for j,w in enumerate(orthbank):
            # Literal dyadic normalization, deliberately varying norms.
            target=F(1,2)+F((j+seed)%7-3,1000)
            r=sqrtdown(q(k*target)/(w.T*w)[0],100)
            z=q(r)*w
            b.append(z)
            test('actual_fixed_plane_and_radial',z[-1]==(x.T*z)[0]==(g.T*z)[0]==0)
            test('actual_unequal_norm_guards',q(F(49*k,100))<=(z.T*z)[0]<=q(F(51*k,100)))
            for w0 in b[:-1]:test('actual_rational_bank_orthogonal',(w0.T*z)[0]==0)
        Q=sum((z*z.T/k for z in b),sp.zeros(n))
        P=sum((z*z.T/(z.T*z)[0] for z in b),sp.zeros(n))
        test('actual_covariance_range',psd(Q-q(F(49,100))*P) and psd(q(F(51,100))*P-Q))
        C=q(F(9,10))*U*U.T
        test('actual_covariance_domination',psd(C-Q))
        cands=[t*z for z in b for t in (-1,1)]
        test('literal_signed_second_moment',sum((z*z.T/(2*k) for z in cands),sp.zeros(n))==Q)
        test('literal_signed_first_moment',sum(cands,sp.zeros(n,1))==sp.zeros(n,1))
        h=q(F(1,1<<16))
        Cp=C-h*h*Q
        h0=sp.trace(C)-sp.trace(Cp)
        test('actual_matched_withdrawal',h0==h*h*sp.trace(Q))
        for z in cands:
            xp=x+h*z
            test('actual_radial_gain',(xp.T*xp)[0]-(x.T*x)[0]==h*h*(z.T*z)[0])
            test('actual_support_curve_floor',psd(Cp-(1-h*h)*C))

# Difference-and-polarize actual polynomial covariance scores with a
# nonzero quadratic finite-difference bias.
for r in range(2,7):
    G=sp.Matrix(r,r,lambda i,j:q(F((i+1)*(j+1),127)))
    C=q(F(1,2))*sp.eye(r)
    beta=q(F(1,1<<24))
    def E(C):return sp.trace(G*C)+fn2(C)/3
    target=G+2*C/3
    D=sp.zeros(r)
    def report(vv):
        return (E(C)-E(C-beta*vv))/beta
    for i in range(r):
        z=sp.eye(r)[:,i]
        D[i,i]=report(z*z.T)
        test('actual_finite_difference_bias',target[i,i]-D[i,i]==beta/3)
    for i in range(r):
        for j in range(i+1,r):
            z=sp.eye(r)[:,i]+sp.eye(r)[:,j]
            a=report(z*z.T/2)
            D[i,j]=D[j,i]=a-(D[i,i]+D[j,j])/2
            test('literal_finite_difference_polarization',D[i,j]==target[i,j])

for l in range(32,1025):
    tau=F(1,6)
    hi=(F(1)-F(1,64)-tau-F(9,16))*l/F(7,16)
    test('worst_high_dimension',hi>=F(7*l,12))
    test('two_constraints_dimension',hi-F(l,64)-2>=F(l,2))
    test('strict_abort_ledger',2048*(F(l,64)-F(l,1024))==30*l)
    test('dust_total',6*delta<F(1,1024))
    test('radial_grid_loss',F(49*l,200)-F(2*l,1000*l)>=F(l,16))
    for B in (2,3,7,770):
        test('uniform_phase_count',128*(B+4)+130<=400*(B+1))
test('square_constant',5+4*(7*(128*774+129)+64)<10**7)
test('rectangular_constant',36+4*7*400*195+256<10**7)
print(json.dumps({'checks':counts,'schema':'rational-matrix-spencer-v1','total':sum(counts.values())},sort_keys=True,indent=2))
