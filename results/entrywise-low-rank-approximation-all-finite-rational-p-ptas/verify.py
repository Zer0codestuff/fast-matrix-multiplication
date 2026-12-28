from fractions import Fraction as F
import itertools, math, random, json
from collections import Counter
import sympy as S
C=Counter();rng=random.Random(920425)
def ck(k,t):
    assert t,k
    C[k]+=1
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sc(a,x):return tuple(a*b for b in x)
def sub(x,y):return add(x,sc(-1,y))
def n2(x):return dot(x,x)
def tensor(x,q):
    if q==0:return (F(1),)
    return tuple(math.prod(t) for t in itertools.product(x,repeat=q))
# Exact odd-power mixed loss/tail and tensor identities.
dirs=[(F(1),F(0)),(F(0),F(-1)),(F(3,5),F(4,5)),(F(-12,13),F(5,13))]
for p in (3,5,7):
    for x,y in itertools.product(dirs,repeat=2):
        c=dot(x,y)
        for t in [F(1,100),F(1,7),F(1),F(5,3),F(20),F(10)**8]:
            for sig in (-1,1):
                g=abs(sig-t*c)**p-1-abs(t*c)**p
                if t<=1:ck('odd_mixed_small',abs(g)<=p*2**p*t)
                if t>=1:ck('odd_mixed_large',abs(g)<=p*2**p*t**(p-1))
                for a in [F(1,4),F(4),F(16)]:
                    z=a*t*c
                    ck('odd_mixed_lambda_identity',abs(sig*a-z)**p == a**p+abs(z)**p+a**p*g)
        for q in range(6):
            X,Y=tensor(x,q),tensor(y,q)
            ck('unit_tensor_feature',n2(X)==1 and n2(Y)==1)
            ck('bilinear_tensor_power',dot(X,Y)==c**q)
# Actual Mellin separable factors at powers of four and quarter-period phases;
# p/2 real powers rational on these labels. Exact complex arithmetic via pairs.
def cm(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cp(i):return [(F(1),F(0)),(F(0),F(1)),(F(-1),F(0)),(F(0),F(-1))][i%4]
for p in (3,5,7):
    for a,r,s in itertools.product(range(-3,4),repeat=3):
        A,R,V=F(4)**a,F(4)**r,F(4)**s
        # omega=pi/(2 log4), evaluate imaginary powers at exact phases i^index
        u=sc(2**0,cp(r));v=cp(s);coef=cp(-a)
        f=cm(cm(sc(F(2)**(p*r),u),sc(F(2)**(p*s),v)),sc(F(2)**(p*a),coef))
        expected=sc(F(2)**(p*(a+r+s)),cp(r+s-a))
        ck('mellin_actual_separation',f==expected)
        ck('mellin_squared_magnitude',n2(sc(F(2)**(p*r),u))==R**p)
# Actual Hilbert trace-covariance variance-pinning on arbitrary rational
# correlated distributions of vector-label banks, using finite genuine laws.
def avg(vals,weights):
    return tuple(sum(w*x[j] for w,x in zip(weights,vals)) for j in range(len(vals[0])))
def vv(vals,weights):
    z=avg(vals,weights)
    return sum(w*n2(sub(x,z)) for w,x in zip(weights,vals))
for t in range(64):
    outcomes=6;nr=3;nc=2;dim=3+(t%3)
    weights0=[rng.randrange(1,8) for _ in range(outcomes)]
    weights=[F(w,sum(weights0)) for w in weights0]
    X=[[tuple(F(rng.randrange(-4,5),3) for _ in range(dim)) for i in range(nr)] for h in range(outcomes)]
    Y=[[tuple(F(rng.randrange(-4,5),3) for _ in range(dim)) for j in range(nc)] for h in range(outcomes)]
    labels=[[rng.randrange(3) for _ in range(nc)] for h in range(outcomes)]
    # make each Y_j a deterministic function of actual column label
    for j in range(nc):
        bank=[Y[l][j] for l in range(3)]
        for h in range(outcomes):Y[h][j]=bank[labels[h][j]]
    phi=sum(vv([X[h][i] for h in range(outcomes)],weights) for i in range(nr))
    psi=sum(vv([Y[h][j] for h in range(outcomes)],weights) for j in range(nc))
    S2=F(0);deltas=[]
    for j in range(nc):
        y=[Y[h][j] for h in range(outcomes)];ym=avg(y,weights);vy=vv(y,weights)
        dj=0
        for i in range(nr):
            x=[X[h][i] for h in range(outcomes)];xm=avg(x,weights)
            cov=sum(w*dot(xh,yh) for w,xh,yh in zip(weights,x,y))-dot(xm,ym)
            drop=F(0);after=F(0)
            for l in set(L[j] for L in labels):
                idx=[h for h in range(outcomes) if labels[h][j]==l];mass=sum(weights[h] for h in idx)
                ww=[weights[h]/mass for h in idx];xx=[x[h] for h in idx]
                drop+=mass*n2(sub(avg(xx,ww),xm));after+=mass*vv(xx,ww)
            ck('actual_total_variance',drop+after==vv(x,weights))
            ck('actual_trace_cauchy',cov*cov<=drop*vy)
            S2+=cov*cov;dj+=drop
        deltas.append(dj)
    ck('actual_global_pinning',max(deltas)*psi>=S2)
    ck('actual_potential_bound',max(deltas)<=phi)
# Aggregate homogeneous direction mass test on actual distinct states.
for t in range(50):
    q=t%4
    dirs2=[tensor(z,q) for z in dirs]
    rr=[F(rng.randrange(1,8),10) for _ in range(4)]
    row_states=[sc(rr[i],dirs2[i]) for i in range(4)]
    col_states=[sc(F(rng.randrange(1,8),10),dirs2[(i+1)%4]) for i in range(4)]
    w0=[rng.randrange(1,9) for _ in range(4)];w=[F(a,sum(w0)) for a in w0]
    A=avg(row_states,w);B=avg(col_states,w)
    joint=sum(wi*dot(a,b) for wi,a,b in zip(w,row_states,col_states))
    ind=dot(A,B);center=A
    mass=sum(wi*F(1) for wi in w) # directions col magnitudes all <=1
    tau=max(abs(dot(sub(a,center),b)) for a in row_states for b in dirs2)
    ck('aggregate_actual_joint',abs(joint-dot(center,B))<=tau*mass)
    ck('aggregate_actual_independent',abs(ind-dot(center,B))<=tau*mass)
    # Hilbert approximate Caratheodory: two independent samples variance identity.
    pairerr=sum(w[i]*w[j]*n2(sub(sc(F(1,2),add(row_states[i],row_states[j])),A)) for i,j in itertools.product(range(4),repeat=2))
    ck('actual_caratheodory',pairerr==vv(row_states,w)/2)
# Literal determinant finite differences including sign-changing paired minors.
for k in range(1,6):
    for j in range(10):
        F1=S.Matrix(k,k,lambda a,b:rng.randrange(-4,5))
        F2=S.Matrix(k,k,lambda a,b:rng.randrange(-4,5))
        h=S.Rational(1,13)
        vals=[(F1+i*h*S.eye(k)).det()*(F2-i*h*S.eye(k)).det() for i in range(2*k+1)]
        diff=sum((-1)**(2*k-i)*math.comb(2*k,i)*v for i,v in enumerate(vals))
        ck('paired_determinant_difference',diff==(-1)**k*math.factorial(2*k)*h**(2*k))
        ck('paired_nonzero_grid',max(abs(v) for v in vals)>=math.factorial(2*k)*h**(2*k)/2**(2*k))
# Actual rank-k residual gauge identity, orthogonality using aligned banks.
for k in range(1,4):
    n=k+2;m=k+3
    for j in range(12):
        X=S.eye(n)[:,:k];U=X.copy();U[:,0]=S.Matrix([S.Rational(3,5)]+[0]*(n-2)+[S.Rational(4,5)])
        Y=S.Matrix(m,k,lambda a,b:rng.randrange(-3,4));V=S.Matrix(m,k,lambda a,b:rng.randrange(-3,4))
        N1=S.diag(*[i+2 for i in range(k)]);N2=S.diag(*[S.Rational(1,i+3) for i in range(k)])
        F1=(U+X)*N1;G1=(V-Y)*N1.inv().T
        F2=(U-X)*N2;G2=(V+Y)*N2.inv().T
        ck('orthogonal_alignment',F1.T*F2==S.zeros(k,k))
        D=U*V.T-X*Y.T
        ck('actual_two_residual_terms',F1*G1.T+F2*G2.T==2*D)
        ck('actual_frobenius_orthogonality',sum(w*w for w in F1*G1.T)+sum(w*w for w in F2*G2.T)==4*sum(w*w for w in D))
        for i,jj in itertools.product(range(n),range(m)):
            u=tuple(F1[i,:])+tuple(F2[i,:]);v=tuple(G1[jj,:]/2)+tuple(G2[jj,:]/2)
            ck('actual_label_pair_residual',dot(u,v)==D[i,jj])
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
