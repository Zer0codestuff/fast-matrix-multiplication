import itertools as it
import json
from collections import Counter
import sympy as s
from sympy import I, Matrix, Rational as R, eye, zeros

count = Counter()
x = s.symbols('x')
ell, pi, tau = s.symbols('ell pi tau', real=True)

def eq(a,b,tag):
    if isinstance(a,s.MatrixBase):
        assert a.shape == b.shape
        assert all(s.expand(u-v)==0 for u,v in zip(a,b)), (tag,a,b)
    else:
        assert s.expand(a-b)==0, (tag,a,b)
    count[tag]+=1

def guard(v,tag):
    assert bool(v),tag
    count[tag]+=1

def poly_at(p,A):
    n=A.rows
    v=zeros(n)
    for c in s.Poly(p,x).all_coeffs():
        v=v*A+c*eye(n)
    return v

def projector(M,lam,labels):
    n=M.rows
    # The fixture knows only the distinct algebraic labels, not a basis.
    f=(x-lam)**n
    g=s.prod((x-a)**n for a in labels if a!=lam)
    inv=s.invert(g,f,x)
    return poly_at(s.rem(s.expand(g*inv),f*g,x), M).applyfunc(s.expand)

def lognil(M,lam,P):
    n=M.rows
    N=(M/lam-eye(n))*P
    L=zeros(n)
    B=P
    for j in range(1,n):
        B=B*N
        L += R((-1)**(j+1),j)*B
    return L

def expnil(L,P):
    n=L.rows
    out=P
    B=P
    for j in range(1,n):
        B=B*L
        out+=B/s.factorial(j)
    return out

def jblock(lam,m):
    J=lam*eye(m)
    for j in range(m-1): J[j,j+1]=R(j+1,3)
    return J

cases=[
  [(R(1,2),2),(R(1,2),2),(-R(1,3),1)],
  [(R(2,3),3),(R(1,4),2),(-R(1,2),1)],
  [(-R(1,2),2),(-R(1,2),2),(R(1,3),1)],
  [(R(1,2)+I*R(1,3),2),(R(1,2)-I*R(1,3),2),(R(1,3),1)],
  [(R(1,2),1),(R(1,2),1),(R(1,2),1),(-R(1,4),2)],
  [(R(1,3),3)],
]
for case in cases:
    J=s.diag(*(jblock(l,m) for l,m in case))
    n=J.rows
    labels=list(dict.fromkeys(l for l,m in case))
    # A non-orthogonal exact similarity, plus actual primary-block projectors.
    for seed in range(3):
        U=eye(n)
        for i in range(n):
            for j in range(i+1,n):
                U[i,j]=R(((i+1)*(j+3)+seed)%5-2,3)
        V=U.inv()
        M=(U*J*V).applyfunc(s.expand)
        P={l:projector(M,l,labels) for l in labels}
        eq(sum(P.values(),zeros(n)),eye(n),'projector_sum')
        L=zeros(n)
        index=0
        expected={l:zeros(n) for l in labels}
        S0=zeros(n)
        vals={}
        shifts={}
        for i,(l,m) in enumerate(case):
            vals[l]=s.Symbol('a'+str(labels.index(l)))
            shifts[i]=i%3-1
            for j in range(index,index+m):
                expected[l][j,j]=1
                S0[j,j]=vals[l]+shifts[i]*tau
            index+=m
        for l in labels:
            eq(P[l],(U*expected[l]*V).applyfunc(s.expand),'actual_primary')
            eq(P[l]**2,P[l],'projector_idempotent')
            eq(M*P[l],P[l]*M,'projector_commutes')
            for k in labels:
                if k!=l: eq(P[l]*P[k],zeros(n),'projector_orthogonal')
            Lp=lognil(M,l,P[l])
            L+=Lp
            eq(Lp**n,zeros(n),'actual_nilpotence')
            eq(expnil(Lp,P[l]),M*P[l]/l,'literal_nilpotent_exp')
        S=(U*S0*V).applyfunc(s.expand)
        Q=S+L
        eq(Q*M,M*Q,'actual_generator_commutes')
        eq(L*S,S*L,'commuting_nilpotent_subtraction')
        for l in labels:
            # Multiply only on the primary space; the scalar branch is symbolic.
            F=P[l]
            for k in (-1,0,1):
                F=((Q-L-(vals[l]+k*tau)*eye(n))*F).applyfunc(s.expand)
            eq(F,zeros(n),'actual_branch_polynomial')
            bad=P[l]
            # Intentionally omit every physically used branch.
            for k in (3,4):
                bad=((S-(vals[l]+k*tau)*eye(n))*bad).applyfunc(s.expand)
            guard(bad!=zeros(n),'wrong_branch_excluded')
        # A nonzero extra nilpotent in a repeated-eigenvalue space cannot pass
        # any square-free branch test. Verify by the literal physical polynomial.
        for l,m in case:
            if m>1:
                N=(M/l-eye(n))*P[l]
                Bbad=vals[l]*P[l]+N
                Btest=P[l]
                for k in (-1,0,1):
                    Btest=((Bbad-(vals[l]+k*tau)*eye(n))*Btest).applyfunc(s.expand)
                guard(Btest!=zeros(n),'nonsemisimple_residual_rejected')
                break

# Physical rational stochastic defective examples, exact branch matrices.
for a in (R(0),R(1,16),R(1,8),R(1,4),R(1,2)):
    M=Matrix([[R(1,2),a,R(1,2)-a],[0,R(1,2),R(1,2)],[0,0,1]])
    n=3
    labels=[R(1,2),s.Integer(1)]
    P={l:projector(M,l,labels) for l in labels}
    L=sum((lognil(M,l,P[l]) for l in labels),zeros(3))
    Q=Matrix([[-ell,2*a,ell-2*a],[0,-ell,ell],[0,0,0]])
    eq(M*Q,Q*M,'actual_defective_commutation')
    eq(Q*Matrix([1,1,1]),zeros(3,1),'literal_row_sum')
    eq(Q-L,-ell*P[R(1,2)],'actual_defective_semisimple')
    eq((Q-L+ell*eye(3))*P[R(1,2)],zeros(3),'actual_defective_branch')
    guard(all(t>=0 for t in M),'stochastic_data_nonnegative')
    eq(M*Matrix([1,1,1]),Matrix([1,1,1]),'stochastic_row_sum')
    eq(M.det(),R(1,4),'physical_trace_exponent_product')
    if a<=R(1,4): guard(R(2,3)>2*a,'positive_rate_guard')  # ln 2 > 2/3
    else: guard(1<=2*a,'negative_rate_guard')  # ln 2 < 1

# Repeated positive and negative eigenvalues. The actual Markov matrix is
# algebraic; the two logarithms of the positive case need not coincide.
J=Matrix.ones(3)/3
P=eye(3)-J
K=Matrix([[0,1,-1],[-1,0,1],[1,-1,0]])/s.sqrt(3)
eq(K*K,-P,'actual_rotation_square')
eq(K*P,K,'rotation_on_primary')
eq(K*J,zeros(3),'rotation_zero_on_stationary')
for k in (-2,-1,0,1,2):
    lam=R((-1)**abs(k),2**20)
    M=J+lam*P
    Q=-20*ell*P+k*pi*K
    eq(M*Q,Q*M,'repeated_actual_commutation')
    eq(Q*Matrix([1,1,1]),zeros(3,1),'repeated_rate_sum')
    eq(M*Matrix([1,1,1]),Matrix([1,1,1]),'repeated_stochastic_sum')
    guard(all(z>0 for z in M),'repeated_positive_data')
    eq(M.det(),R(1,2**40),'repeated_trace_determinant')
    eq(Q.trace(),-40*ell,'repeated_generator_trace')
    LP=Q+20*ell*eye(3)
    F=(LP-k*pi*I*eye(3))*(LP+k*pi*I*eye(3))*P
    assert all(s.simplify(z)==0 for z in F)
    count['repeated_physical_branch']+=1
    # 20 ln2/3 > 40/9, and |k| pi/sqrt(3) < 2*(22/7)/(5/3).
    guard(R(40,9)>abs(k)*R(22,7)/R(5,3),'repeated_rate_positive_certified')

# Exact logarithmic relations with algebraic exponential endpoints. Formal
# coordinates a=log 2, b=log 3, c=i*pi. Include conjugates and the loop.
E=Matrix([[1,0,0],[0,1,0],[0,0,1],[2,1,1],[1,-1,-2],[0,0,3],[0,0,2],[0,0,-1]])
endpoints=[R(2)**u*R(3)**v*s.Integer(-1)**w for u,v,w in E.tolist()]
for inds in it.combinations(range(8),3):
    for vals in it.product((-2,-1,0,1,2),repeat=3):
        m=[0]*8
        for i,v in zip(inds,vals): m[i]=v
        u,v,w=(Matrix([m])*E).tolist()[0]
        prod=s.prod(a**e for a,e in zip(endpoints,m))
        eq(prod,R(2)**u*R(3)**v*s.Integer(-1)**w,'literal_exp_product')
        one=(prod==1)
        guard(one==(u==0 and v==0 and w%2==0),'algebraic_exp_relation')
        if one:
            # The argument divided by 2*pi is exactly w/2 here.
            guard((w==0)==(u==v==w==0),'winding_relation')
            count['nonzero_wind']+=int(w!=0)
z=s.symbols('z0:8')
a,b,c=s.symbols('a b c')
sub=dict(zip(z,list(E*Matrix([a,b,c]))))
relations=E.T.nullspace()
for v in relations:
    eq(sum(v[i]*z[i] for i in range(8)).subs(sub),0,'genuine_linear_log_relation')
RR=Matrix.hstack(*relations).T.rref()[0]
piv=Matrix.hstack(*relations).T.rref()[1]
rewrite={z[j]:-sum(RR[k,i]*z[i] for i in range(8) if i!=j) for k,j in enumerate(piv)}
for j in range(24):
    pp=sum((j+i+1)*z[i]*(z[(i+j+1)%8]+1) for i in range(8))
    pv=sum((j+i+1)*(z[(i+j)%8]+1)*sum(v[k]*z[k] for k in range(8)) for i,v in enumerate(relations))
    eq(pv.subs(rewrite,simultaneous=True),0,'formal_relation_ideal_zero')
    eq(pp.subs(rewrite,simultaneous=True).subs(sub),pp.subs(sub),'relation_reduction_exact')

print(json.dumps({'checks':dict(sorted(count.items())),'total':sum(count.values()),'external_schanuel_not_tested':True},sort_keys=True,indent=2))

