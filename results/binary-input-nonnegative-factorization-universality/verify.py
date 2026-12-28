#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools as it
import json
from collections import Counter

count=Counter()
def ck(v,label):
    assert v,label
    count[label]+=1

def trans(A): return [list(row) for row in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def mm(A,B):
    Bt=trans(B)
    return [[sum(a*b for a,b in zip(u,v)) for v in Bt] for u in A]
def dot(A,B):return sum(a*b for u,v in zip(A,B) for a,b in zip(u,v))
def f2(A):return dot(A,A)
def norm1(A):return sum(abs(x) for r in A for x in r)
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def scale(A,t):return [[a*t for a in r] for r in A]
def psd(A):
    A=[list(map(Q,r)) for r in A]
    n=len(A)
    for i in range(n):
        d=A[i][i]
        if d<0:return False
        if d==0:
            if any(A[i][j] for j in range(i+1,n)):return False
        else:
            for j in range(i+1,n):
                for k in range(i+1,n):A[j][k]-=A[j][i]*A[i][k]/d
    return True
mod={2:3,4:7,8:11,16:19}
def mul(a,b,q):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&q:a^=mod[q]
        b>>=1
    return c
def ch(a,b):return -1 if (a&b).bit_count()%2 else 1
def labels(q):return list(it.product(range(q),repeat=2))
def block(q,S):
    ls=labels(q)
    return [[int((y^w^mul(x,z,q)) in S) for z,w in ls] for x,y in ls]
for q in mod:
    for c in range(1,q):
        K=[[ch(c,mul(x,z,q)) for z in range(q)] for x in range(q)]
        M=mm(K,trans(K))
        for x,z in it.product(range(q),repeat=2):
            ck(M[x][z]==q*(x==z),"actual_character_orthogonality")
    Ss=[set(range(u)) for u in range(q+1)]
    if q<=4:
        Ss=[{x for x in range(q) if j>>x&1} for j in range(1<<q)]
    if q<=8:
        for S in Ss:
            B=block(q,S); L=q*q; alpha=Q(len(S),q)
            ck(B==trans(B),"physical_symmetry")
            for r in B:
                ck(sum(r)==q*len(S),"physical_degrees")
            E=[[Q(x)-alpha for x in r] for r in B]
            if q<=4:
                ck(psd(sub(scale(eye(L),q**3),mm(E,trans(E)))),"exact_psd_operator_bound")
            Ls=labels(q)
            for c in range(q):
                coeff=sum(ch(c,e) for e in S)
                for i,(x,y) in enumerate(Ls):
                    for z in range(q):
                        actual=sum(B[i][z*q+w]*ch(c,w) for w in range(q))
                        ck(actual==coeff*ch(c,y^mul(x,z,q)),"physical_fourier_fiber")
    else:
        for u in range(q+1):
            for c in range(q):
                coeff=sum(ch(c,e) for e in range(u))
                ck(coeff**2<=q*q,"character_bound")

def lift(A,L):return [[A[i//L][j//L] for j in range(len(A[0])*L)] for i in range(len(A)*L)]
def mean(X,m,n,L):
    return [[sum(X[i*L+a][j*L+b] for a,b in it.product(range(L),repeat=2))/Q(L*L) for j in range(n)] for i in range(m)]
def bank(A,q,diag):
    m=len(A);n=len(A[0]);L=q*q
    cells=[[block(q,set(range(int(q*a)))) for a in row] for row in A]
    B=[[cells[i//L][j//L][i%L][j%L] for j in range(n*L)] for i in range(m*L)]
    if diag:
        for i in range(m*L): B[i][i]=0
    C=mean(B,m,n,L)
    E=sub(B,lift(C,L))
    return B,C,E
for q in (2,4):
    L=q*q
    for m,n,sym in ((2,3,False),(3,3,True)):
        A=[[Q((i*i+j*j+2*i+2*j)%7,6) if sym else Q((3*i+2*j)%7,6) for j in range(n)] for i in range(m)]
        for diag in (False,True) if sym else (False,):
            B,C,E=bank(A,q,diag)
            ck(mean(E,m,n,L)==[[0]*n for _ in range(m)],"physical_zero_block_means")
            ck(max(abs(C[i][j]-A[i][j]) for i in range(m) for j in range(n))<=Q(1,q)+Q(diag,L),"actual_density_guard")
            ck(all(abs(x)<=1 for row in E for x in row),"centered_entry_cap")
            if diag:
                ck(B==trans(B) and not any(B[i][i] for i in range(len(B))),"simple_graph")
            # A conservative exact squared global bound when diagonal was removed.
            op2=mn=m*n*q**3
            if diag:op2=2*op2+8
            if q==2:ck(psd(sub(scale(eye(len(E)),op2),mm(E,trans(E)))),"whole_bank_psd")
            V=f2(B)-L*L*f2(C)
            ck(V==L*L*sum(c*(1-c) for r in C for c in r),"literal_variance")
            for k,seed in it.product(range(1,4),range(3)):
                U=[[Q((i*(j+1)+seed+2*j)%7,7*k) for j in range(k)] for i in range(m*L)]
                VH=[[Q((j*(i+2)+seed+i)%9,9) for j in range(n*L)] for i in range(k)] if not sym else trans(U)
                X=mm(U,VH)
                Ubar=[[sum(U[a*L+i][h] for i in range(L))/L for h in range(k)] for a in range(m)]
                Vbar=[[sum(VH[h][b*L+i] for i in range(L))/L for b in range(n)] for h in range(k)]
                Y=mm(Ubar,Vbar)
                ck(Y==mean(X,m,n,L),"actual_factor_averaging")
                if sym:ck(Y==mm(Ubar,trans(Ubar)),"symmetric_factor_averaging")
                ck(f2(sub(B,X))==V+f2(sub(lift(C,L),X))-2*dot(E,X),"frobenius_identity")
                ck(f2(sub(lift(C,L),X))>=L*L*f2(sub(C,Y)),"jensen_frobenius")
                ck(dot(E,X)**2<=k*op2*f2(X),"trace_bound_actual_product")
                ck(f2(sub(B,lift(Y,L)))==V+L*L*f2(sub(C,Y)),"actual_lift_loss")
                # Literal positive smoothing preserves nonnegative rank and product interval.
                N=m*n*L*L; c=20; h=Q(1,19); xi=h/(4*k*(c*N+2)**2)
                Up=[[a+xi for a in r] for r in U]; Vp=[[a+xi for a in r] for r in VH]
                Xp=mm(Up,Vp)
                ck(all(xi**2<=b and 0<=b-a<=h/(c*N+2) for r,s in zip(X,Xp) for a,b in zip(r,s)),"physical_smoothing")
                # Exact geometric rounding ratio with a dyadic computational cell.
                # Use deliberately larger rho in fixtures; verify the exact multiplicative bound.
                rho=Q(1,5)
                grid=[xi]
                while grid[-1]<max(max(r) for r in Up):grid.append(grid[-1]*(1+rho))
                # Avoid linear comparison scans.
                import bisect
                Ur=[[grid[bisect.bisect_right(grid,a)-1] for a in r] for r in Up]
                Xr=mm(Ur,Vp)
                ck(all(b/(1+rho)<=a<=b for r,s in zip(Xr,Xp) for a,b in zip(r,s)),"actual_geometric_product")
                ck(len({tuple(r) for r in Xr})<=len({tuple(r) for r in Ur}),"actual_row_classes")

# Exact logarithmic Bregman algebra. A formal scalar is a rational constant
# plus rational coefficients of log primes; equality is literal in this basis.
def factors(a):
    a=Q(a); out=Counter()
    for z,sgn in ((a.numerator,1),(a.denominator,-1)):
        assert z>0
        p=2
        while p*p<=z:
            while z%p==0:out[p]+=sgn;z//=p
            p+=1
        if z>1:out[z]+=sgn
    return dict(out)
def lv(a,coef=1):return {p:Q(v)*coef for p,v in factors(a).items()}
def form(c=0,logs=None):return {0:Q(c),**(logs or {})}
def plus(*xs):
    Z=Counter()
    for X in xs:
        for p,a in X.items():Z[p]+=a
    return {p:a for p,a in Z.items() if a}
def times(X,b):return {p:a*b for p,a in X.items() if a*b}
def phi1(a):return form(1-a,lv(a,a) if a else {})
def kl(a,x):return plus(phi1(a),form(x-1),times(form(0,lv(x)), -a))
for q in (2,4):
    L=q*q
    A=[[Q(1,3),Q(1,2)],[Q(2,3),Q(1,4)]]
    B,C,E=bank(A,q,False); Z=lift(C,L)
    for k in (1,2,3):
        U=[[Q(1+(i+j)%3,2+j) for j in range(k)] for i in range(2*L)]
        VH=[[Q(1+(i+2*j)%4,3+i) for j in range(2*L)] for i in range(k)]
        X=mm(U,VH)
        for i,j in it.product(range(2*L),repeat=2):
            b,c,e,x=Q(B[i][j]),Z[i][j],E[i][j],X[i][j]
            ck(plus(kl(b,x),times(kl(c,x),-1),times(phi1(b),-1),phi1(c),times(form(0,lv(x)),e))=={},"actual_kl_log_identity")
# Half power beta=3/2, rational square cells and exact derivative construction.
def power_phi(t,s):return (t*s-Q(3,2)*t+Q(1,2))/Q(3,4)
def power_d(a,sa,x,sx):return power_phi(a,sa)-power_phi(x,sx)-2*(sx-1)*(a-x)
for a0,c0,x0 in it.product(range(5),range(5),range(1,8)):
    sa,sc,sx=Q(a0,4),Q(c0,4),Q(x0,3)
    a,c,x=sa**2,sc**2,sx**2
    ck(power_d(a,sa,x,sx)-power_d(c,sc,x,sx)==power_phi(a,sa)-power_phi(c,sc)-2*(sx-1)*(a-c),"actual_half_power_identity")
    ck(power_d(a,sa,x,sx)>=0,"half_power_nonnegative")
    # D_xx formula beta=3/2 and signed derivative upper.
    ck((x-a)/sx<=sx and (x+a)/(2*sx**3)>=0,"half_power_derivative_guards")
# Exact clique gap, explicit actual symmetric yes witness.
for n in range(2,9):
    d=20*n**3; alpha=Q(n+1,n); M=alpha*d*d
    for J in range(1,n+1):
        gap=(d-1+Q(J,n+1))**2-(d-1+Q(J-1,n+1))**2-20*n*n
        ck(gap>1,"direct_primary_gap")
        # Graph whose first J vertices form a clique, rest isolated.
        C=[[Q(d*(i==j)+int(i<J and j<J and i!=j))-1/alpha for j in range(n)] for i in range(n)]
        lam=d-1+Q(J,n+1)
        S=[[lam/J if i<J and j<J else 0 for j in range(n)] for i in range(n)]
        X=[[Q(d*(i==j)+int(i<J and j<J and i!=j)) for j in range(n)]+[Q(d)] for i in range(n)]
        X.append([Q(d)]*n+[M])
        W=[[1/alpha+(S[i][j]) for j in range(n)]+[Q(d)] for i in range(n)]
        W.append([Q(d)]*n+[M])
        T=f2(C)-lam**2
        ck(f2(sub(X,W))==T,"literal_clique_witness")
        delta=1/(10*M*M)
        ck(T/(M*M)+delta<T/(M*M)+1/(2*M*M)<(T+1)/(M*M)-delta,"scaled_threshold_guard")
# Exact all-rank polynomial q choice guards without square roots.
for m,n,k in it.product(range(1,8),range(1,8),range(1,5)):
    delta=Q(1,23); q=2; goal=(100*(1+k)*m*n/delta)**2
    while q<goal:q*=2
    L=q*q
    # sqrt(k)<=k and sqrt(kmn)<=k mn.
    ck(4*k*m*n*Q(1,1)>0 and 4*k*m*n*Q(1,1)/Q(100*(1+k)*m*n/delta)+8*k*m*n/Q(L)+2*m*n*(Q(1,q)+Q(1,L))<delta,"all_rank_size_guard")
print(json.dumps({"exact_counts":dict(sorted(count.items())),"total":sum(count.values())},sort_keys=True,indent=2))
