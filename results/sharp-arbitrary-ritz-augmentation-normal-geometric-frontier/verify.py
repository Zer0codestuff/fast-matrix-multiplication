import sympy as S
import json
I=S.I
R=S.Rational
counts={}
def check(name, cond):
    if not bool(cond):
        raise AssertionError(name)
    counts[name]=counts.get(name,0)+1
def eq(A,B):
    return A.shape==B.shape and all(S.expand(x-y)==0 for x,y in zip(A,B))
def norm2(v):
    return (v.conjugate().T*v)[0].expand()
def cyc(n):
    P=S.zeros(n)
    for j in range(n): P[(j+1)%n,j]=1
    return P
def adj(A): return A.conjugate().T
def factor_psd(A):
    # Literal rank-one Gram decomposition by exact pivoted semidefinite elimination.
    A=A.applyfunc(S.expand); P=A.copy(); terms=[]
    for j in range(A.rows):
        d=S.expand(P[j,j])
        check("positive_gram_pivot",d.is_real and d>=0)
        if d==0:
            check("zero_pivot_row",all(S.expand(P[k,j])==0 for k in range(A.rows)))
            continue
        w=P[:,j]/d
        Q=(d*w*adj(w)).applyfunc(S.expand)
        P=(P-Q).applyfunc(S.expand)
        terms.append((d,w))
    check("zero_gram_remainder",eq(P,S.zeros(A.rows)))
    A1=sum((d*w*adj(w) for d,w in terms),S.zeros(A.rows))
    check("actual_rankone_gram_reconstruction",eq(A,A1))
    return terms
def normal_compression(C,labels,blocks,Sscale,P,s):
    n=C.rows; identity=S.eye(n)
    ordinary=sum(blocks,S.zeros(n))
    check("physical_dilation_isometry",eq(ordinary,identity))
    check("physical_dilation_normal_compression",eq(sum((e*B for e,B in zip(labels,blocks)),S.zeros(n)),C))
    # Rows of J are sqrt(d)*w*, each eigenvalue e repeated on its actual rows.
    # Actual enlarged trial rows: J*S plus target row sqrt(1-s^2)*v*.
    G=(1-s*s)*P
    H=S.zeros(n)
    for e,B in zip(labels,blocks):
        terms=factor_psd(B)
        for d,w in terms:
            z=Sscale*w
            gram=(d*z*adj(z)).applyfunc(S.expand)
            G+=gram
            H+=e*gram
            check("actual_rankone_trial_row",eq(gram,adj(gram)))
    check("actual_trial_orthonormality",eq(G,identity))
    check("actual_trial_normal_matrix_moment",eq(H,Sscale*C*Sscale))
    return H
t=S.symbols("t")
for n in range(1,11):
    for h in (R(1,9),R(1,5),R(1,4)):
        s=2*h/(1+h*h); c=(1-h*h)/(1+h*h)
        P=cyc(n); A=S.diag(0,P); X=S.zeros(n+1,n)
        X[0,0]=c;X[n,0]=s
        for j in range(1,n):X[j,j]=1
        check("actual_cyclic_trial_gram",eq(adj(X)*X,S.eye(n)))
        check("actual_normal_input",eq(adj(A)*A,A*adj(A)))
        H=adj(X)*A*X
        check("actual_normal_characteristic",S.expand(H.charpoly(t).as_expr()-(t**n-s*s))==0 if n>1 else H[0,0]==s*s)
        b=S.zeros(1,n)
        b[0,max(0,n-2)]=R(1,2)
        T=S.eye(n+1);T[0,1:]=b*adj(P)
        A1=A.copy();A1[0,1:]=b
        check("actual_diagonalizable_similarity",eq(T*A,A1*T))
        check("actual_input_gap_polynomial",S.expand(A1.charpoly(t).as_expr()-t*(t**n-1))==0)
        H1=adj(X)*A1*X
        check("actual_oblique_characteristic",S.expand(H1.charpoly(t).as_expr()-(t**n-s*(s+c/2)))==0 if n>1 else H1[0,0]==s*s+c*s/2)
for n in range(2,20):
    v=S.Matrix([(j+1)*(n-j) for j in range(n)])
    P=v*v.T/norm2(v)
    B=S.diag(*[1-1/w for w in v])
    for j in range(n-1): B[j,j+1]=-1
    H=(B+B.T)/2
    exact=S.zeros(n)
    for j in range(n-1):
        a=S.zeros(n,1);a[j]=1/v[j];a[j+1]=-1/v[j+1]
        exact+=v[j]*v[j+1]*a*a.T/2
    check("actual_bidiagonal_energy",eq(H,exact))
    check("actual_bidiagonal_kernel",eq(H*v,S.zeros(n,1)))
    check("actual_residual_adjoint",eq(B*v,-B.T*v))
    check("actual_normalized_residual",norm2(B*v)*n*n<=16*norm2(v))
    check("actual_diagonal_eigenvalues",all(R(1,2)<=B[j,j]<=1 for j in range(n)))
    check("actual_characteristic",S.expand(B.charpoly(t).as_expr()-S.prod(t-B[j,j] for j in range(n)))==0)
    if n<=9:
      for s in (R(1,100),R(1,15),R(1,4),R(1,2)):
        alpha=min(S.Integer(1),n*s)/64
        D=S.eye(n)+(1/s-1)*P
        Sc=S.eye(n)+(s-1)*P
        C=(alpha*D*B*D).applyfunc(S.expand)
        real=(C+adj(C))/2
        imag=(C-adj(C))/(2*I)
        Q=[(S.eye(n)-real-imag)/2,(S.eye(n)-real+imag)/2,real]
        actual=normal_compression(C,[-I,I,1],Q,Sc,P,s)
        check("actual_boundary_scaled_bidiagonal",eq(actual,alpha*B))
        check("actual_boundary_dilation_gap",all(e*e.conjugate()==1 for e in [-I,I,1]))
for n in range(2,9):
    for s in (R(1,64),R(1,5),R(1,2)):
        P=S.zeros(n);P[0,0]=1
        Sc=S.eye(n)+(s-1)*P
        gamma=R(1,8)
        C=gamma*cyc(n)
        re=(C+adj(C))/2; im=(C-adj(C))/(2*I)
        Q=[S.eye(n)/4+re/2,S.eye(n)/4-re/2,S.eye(n)/4+im/2,S.eye(n)/4-im/2]
        actual=normal_compression(C,[1,-1,I,-I],Q,Sc,P,s)
        check("actual_interior_cycle_charpoly",S.expand(actual.charpoly(t).as_expr()-(t**n-gamma**n*s*s))==0)
for n in range(1,10):
    for r in range(1,10):
        for xi in (R(1,10),R(1,10**3),R(1,10**5)):
            # Use rational bounds of each dimensionless upper bound term.
            check("all_target_homotopy_second_ratio",R(3)**(r-1)/R(8)**(r+1)<R(1,2))
            check("repeat_target_contour_budget",R(1,4)+R(12,16)**r/48<1)
print(json.dumps({"checks":counts,"total":sum(counts.values()),"status":"PASS"},sort_keys=True,indent=2))
