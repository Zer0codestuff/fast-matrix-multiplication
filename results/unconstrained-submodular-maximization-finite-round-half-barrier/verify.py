#!/usr/bin/env python3
"""Exact rational construction and proof-component controls; no numerical fitting."""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm, prod
import random, json
from collections import Counter

checks = Counter()
def ck(name, condition):
    assert condition, name
    checks[name] += 1

def span(m, n, k):
    return range(k*(m//n), (k+1)*(m//n))
def groups(m,n):
    return [list(span(m,n,k)) for k in range(n)]
def avgv(v,n):
    m=len(v); out=[F(0)]*m
    for g in groups(m,n):
        a=sum((v[i] for i in g),F(0))/len(g)
        for i in g:out[i]=a
    return out

def avgrows(A,n):
    m=len(A);out=[None]*m
    for g in groups(m,n):
        a=[sum((A[i][j] for i in g),F(0))/len(g) for j in range(m)]
        for i in g:out[i]=a[:]
    return out

def avgcols(A,n):
    m=len(A);out=[]
    for a in A:
        out.append(avgv(a,n))
    return out

def matvec(A,x):
    return [sum((a*b for a,b in zip(row,x) if a and b),F(0)) for row in A]
def dot(a,b):return sum((x*y for x,y in zip(a,b) if x and y),F(0))
def diag_left(v,A):return [[a*x for x in row] for a,row in zip(v,A)]
def transpose(A):return [list(x) for x in zip(*A)]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def skewext(v,M,n):
    L=diag_left(v,avgcols(M,n)); PL=avgrows(L,n)
    A=sub(sub(L,transpose(L)),PL)
    ck('prescribed_L_fixed_on_domain',avgcols(L,n)==L)
    ck('exact_prescribed_skew_extension',avgcols(A,n)==L)
    for i in range(len(A)):
        for j in range(len(A)):
            ck('skew_extension_entries',A[i][j]==-A[j][i])
    return A

def solve(A,b):
    D=[list(row)+[v]for row,v in zip(A,b)];n=len(b)
    for j in range(n):
        p=next(i for i in range(j,n)if D[i][j]);D[j],D[p]=D[p],D[j]
        v=D[j][j]
        for k in range(j,n+1): D[j][k]/=v
        for i in range(j+1,n):
            v=D[i][j]
            if v:
                for k in range(j,n+1):D[i][k]-=v*D[j][k]
    x=[F(0)]*n
    for j in reversed(range(n)):
        x[j]=D[j][n]-sum(D[j][k]*x[k]for k in range(j+1,n))
    ck('exact_inverse_times_b',matvec(A,x)==b)
    return x

def construct(r):
    ns=[2**j for j in range(r+1)];m=ns[-1]
    M0=[[F(int(i==j),2)+sum((F(ns[t],m) for t in range(r) if i//(m//ns[t])==j//(m//ns[t])),F(0))/(2*r)for j in range(m)] for i in range(m)]
    M=[a[:] for a in M0]
    for i in range(m):
        ck('M0_stochastic_baseline',sum(M0[i])==1)
        for j in range(m):ck('M0_entry_bound',M0[i][j]>=F(1,2*r*m))
    for n in ns:
        AM=avgrows(M0,n)
        for i in range(m):
            for k in range(m):ck('hierarchical_baseline_positive_comparison',0<=AM[i][k]<=2*r*M0[i][k])
    b=[F(1) if i<m//2 else F(-1) for i in range(m)];v=b[:]
    for j in range(1,r):
        p,q=ns[j-1:j+1];vmax=max(abs(x)for x in v)
        L=diag_left(v,avgcols(M,p));PL=avgrows(L,p)
        A=skewext(v,M,p)
        ck('skew_extension_inside_Hj',avgrows(A,q)==A and avgcols(A,q)==A)
        VPjM=diag_left(v,avgrows(M,q));R=sub(A,VPjM)
        B=sub(avgcols(R,q),avgcols(R,p))
        ck('actual_B_domain',avgcols(B,q)==B and all(x==0 for row in avgcols(B,p)for x in row))
        ck('actual_B_range',avgrows(B,q)==B)
        K=384*r**3*vmax
        sign=[F(1)if (i//(m//ns[j+1]))%2==0 else F(-1)for i in range(m)]
        T=diag_left([a/K for a in sign],B)
        perturb=add(T,transpose(T));Mnew=add(M,perturb)
        w=[K*x for x in sign];vnew=[a+x for a,x in zip(v,w)]
        ck('binary_child_zero_mean',all(x==0 for x in avgv(sign,q)))
        ck('literal_T_range',avgrows(T,ns[j+1])==T and all(x==0 for row in avgrows(T,q)for x in row))
        ck('literal_T_domain',avgcols(T,q)==T and all(x==0 for row in avgcols(T,p)for x in row))
        ck('literal_binary_moment_operator',diag_left(w,T)==B)
        for i in range(m):
            ck('M_stage_stochastic',sum(Mnew[i])==1)
            for k in range(m):
                z=M0[i][k]
                ck('hierarchical_L_bound',abs(L[i][k])<=3*r*vmax*z and abs(PL[i][k])<=3*r*vmax*z)
                ck('hierarchical_A_bound',abs(A[i][k])<=9*r*vmax*z)
                ck('hierarchical_VPjM_bound',abs(VPjM[i][k])<=3*r*vmax*z)
                ck('hierarchical_B_bound',abs(B[i][k])<=48*r*r*vmax*z)
                ck('binary_positive_coupling_bound',abs(perturb[i][k])<=z/(4*r))
                ck('positive_comparison_preserved',3*z/4<=Mnew[i][k]<=5*z/4)
        C=avgrows(diag_left(vnew,avgcols(Mnew,q)),q)
        for i in range(m):
            for k in range(m):ck('actual_all_Hj_skew_compatibility',C[i][k]==A[i][k])
        ck('visible_bias_preserved',avgv(vnew,2)==b)
        ck('exact_amplitude_growth',max(abs(x)for x in vnew)==(1+384*r**3)*vmax)
        M,v=Mnew,vnew
    Vr=(1+384*r**3)**(r-1)
    ck('exact_final_amplitude',max(abs(x)for x in v)==Vr and all(a.denominator==1 for a in v))
    for i in range(m):
        ck('M_proved_row_norm_perturbation',sum(abs(a-z)for a,z in zip(M[i],M0[i]))<=F(1,4))
        ck('M_stochastic',sum(M[i])==1)
        for j in range(m):ck('M_symmetric_positive',M[i][j]==M[j][i] and M[i][j]>=F(1,4*r*m))
    for j in range(r):
        Z=avgcols(M,ns[j]);ck('M_one_layer',avgrows(Z,ns[j+1])==Z)
    N=skewext(v,M,ns[r-1])
    for row in N:ck('N_infinity_bound',sum(abs(x)for x in row)<=3*Vr)
    ck('N_ones_equals_v',matvec(N,[F(1)]*m)==v)
    ck('b_dot_v_actual',dot(b,v)==m and sum(v)==0)
    e=F(1,32*r*m*Vr)
    pp=[(1+e*x)/(2*m)for x in v]; pm=[(1-e*x)/(2*m)for x in v]
    D=64*r*m*m*Vr
    for a in pp+pm:
        ck('fine_mass_common_denominator',(D*a).denominator==1)
        ck('fine_mass_uniform_comparison',F(1,4*m)<=a<=F(1,m))
    W=[[(u+e*z)/(2*m)for u,z in zip(a,c)]for a,c in zip(M,N)]
    for i in range(m):
        ck('W_actual_rows_and_columns',sum(W[i])==pp[i] and sum(W[j][i]for j in range(m))==pm[i])
        ck('fine_equal_visible_mass',pp[i]>0 and pm[i]>0 and pp[i]+pm[i]==F(1,m))
        for j in range(m):ck('W_strictly_positive',W[i][j]>=F(1,16*r*m*m))
    al=[a*z for a,z in zip(pp,b)];be=[a*z for a,z in zip(pm,b)];s=sum(al)
    ck('Q_totals_compatible',s==-sum(be))
    Q=[[al[i]/m-be[j]/m-s/(m*m)for j in range(m)]for i in range(m)]
    for i in range(m):ck('Q_actual_rows_and_columns',sum(Q[i])==al[i] and sum(Q[j][i]for j in range(m))==-be[i])
    mb=solve(M,b); k=dot(b,mb)
    ck('positive_definite_quadratic_bound',0<k<=4*m)
    h=e/8
    Dp=[[(a+h*c)/2 for a,c in zip(w,q)]for w,q in zip(W,Q)]
    Dm=[[(a-h*c)/2 for a,c in zip(w,q)]for w,q in zip(W,Q)]
    for i in range(m):
        ck('literal_outgoing_plus',sum(Dp[i])==pp[i]*(1+h*b[i])/2)
        ck('literal_outgoing_minus',sum(Dm[j][i]for j in range(m))==pm[i]*(1+h*b[i])/2)
        for j in range(m):ck('actual_positive_directed_weights',Dp[i][j]>0 and Dm[i][j]>0 and Dp[i][j]+Dm[i][j]==W[i][j])
    cap=F(1,8)+h*h*k/(8*m);planted=F(1,4)+h*e*dot(b,v)/(4*m);gap=planted/2-cap
    ck('strict_half_gap',gap>=e*e/128 and planted<=F(1,2))
    ck('literal_plus_cut',sum(sum(a)for a in Dp)==planted)
    for x in [e,h,cap,planted,gap]+b+v+pp+pm+[x for A in [M,N,W,Dp,Dm] for row in A for x in row]:ck('actual_rational_scalar_type',isinstance(x,F))
    return ns,M,N,b,v,e,h,pp,pm,W,Dp,Dm,cap,planted,gap

# Actual weighted fine-coordinate implementation; index plus first, minus second.
def Fcut(x,Dp,Dm):
    m=len(Dp);a=x[:m];b=x[m:]
    return sum(Dp[i][j]*a[i]*(1-b[j])+Dm[i][j]*b[j]*(1-a[i])for i in range(m)for j in range(m))
def Pweighted(x,n,p):
    m=len(p)//2;out=[F(0)]*(2*m)
    for group in groups(m,n):
        bank=group+[i+m for i in group]
        val=sum(p[i]*x[i]for i in bank)/sum(p[i]for i in bank)
        for i in bank:out[i]=val
    return out
def sq(x,y,p):return sum(w*(u-v)**2 for w,u,v in zip(p,x,y))
def switch(s,R,K,derivatives=False):
    lo=R**2/F(2**K)
    if s<=lo:return (F(1),F(0),F(0)) if derivatives else F(1)
    if s>=R**2:return (F(0),F(0),F(0)) if derivatives else F(0)
    for j in range(K):
        a=lo*2**j
        if s<=2*a:
            u=(s-a)/a; H=10*u**3-15*u**4+6*u**5
            val=1-(j+H)/K
            if derivatives:return (val,-30*u*u*(1-u)**2/(K*a),-60*u*(1-u)*(1-2*u)/(K*a*a))
            return val
    raise AssertionError('annulus')

def theta(z,d,derivatives=False):
    if z<=d:return (F(0),F(0),F(0)) if derivatives else F(0)
    if z>=2*d:return (z,F(1),F(0)) if derivatives else z
    u=(z-d)/d;H=10*u**3-15*u**4+6*u**5
    Hp=30*u*u*(1-u)**2;Hpp=60*u*(1-u)*(1-2*u)
    if derivatives:return (z*H,H+z*Hp/d,2*Hp/d+z*Hpp/(d*d))
    return z*H

def controls(r):
    ns,M,N,b,v,e,h,pp,pm,W,Dp,Dm,cap,planted,gap=construct(r)
    m=len(b);p=pp+pm;rng=random.Random(826+r)
    # Full actual coefficient identities for arbitrary inputs in H_{j-1}; indicators and constant zero span.
    for j in range(1,r+1):
        for gg in range(ns[j-1]+1):
            x=[F(0)]*m
            if gg<ns[j-1]:
                for i in span(m,ns[j-1],gg):x[i]=F(1)
            my=matvec(M,x)
            g=[(1+h*b[i])/2-my[i]for i in range(m)]
            ck('actual_gradient_one_layer',avgv(g,ns[j])==g)
            for i in range(m):
                ck('actual_normalized_plus_gradient',(sum(Dp[i])-dot(W[i],x))/pp[i]==g[i])
                ck('actual_normalized_minus_gradient',(sum(Dm[k][i] for k in range(m))-dot([W[k][i] for k in range(m)],x))/pm[i]==g[i])
    for _ in range(120 if r<4 else 10):
        y=[F(rng.randrange(9),8)for _ in range(m)];z=[a-F(1,2)for a in y]
        val=Fcut(y+y,Dp,Dm)
        ck('literal_visible_quadratic',val==F(1,8)+h*dot(b,z)/(2*m)-dot(z,matvec(M,z))/(2*m))
        ck('literal_visible_gap_bound',0<=val<=cap<planted/2)
    ck('literal_zero_and_full_cut',Fcut([F(0)]*(2*m),Dp,Dm)==0 and Fcut([F(1)]*(2*m),Dp,Dm)==0)
    # Bounded-degree mask: moderate fixture parameters exercise both pieces and
    # exact equalities, not a surrogate for the proof's sufficient K/Hessian bounds.
    K=5;R=F(1,4);A=R*R;delta2=A/F(2**K*4*(r+1));qs=gap/16
    def proj(x,j):return x[:] if j==r+1 else Pweighted(x,ns[j],p)
    def chain(x):
        P=[proj(x,j)for j in range(r+2)]
        layers=[sq(P[l],P[l-1],p)for l in range(1,r+2)]
        tr=[theta(a,delta2)for a in layers]
        tails=[sum(tr[l:])for l in range(r)]
        ph=[switch(a,R,K)for a in tails]
        vals=[Fcut(P[l],Dp,Dm)for l in range(1,r+2)]
        wts=[ph[0]]+[ph[j]-ph[j-1]for j in range(1,r)]+[1-ph[-1]]
        base=vals[-1]+sum(ph[j]*(vals[j]-vals[j+1])for j in range(r))
        ck('actual_monotone_tail_cutoffs_and_weights',all(a>=0 for a in wts) and sum(wts)==1)
        ck('actual_telescoping_convex_combination',base==dot(wts,vals) and 0<=base<=F(1,2))
        for j in range(r):
            raw=sum(layers[j:]);tail=tails[j]
            ck('actual_truncated_tail_error',0<=raw-tail<=A/F(2**(K+1)))
            if 0<ph[j]<1:ck('actual_transition_raw_tail_bound',raw<=F(3,2)*tail)
            if ph[j]>0:ck('actual_support_raw_tail_bound',raw<=F(3,2)*A)
        ss=dot(p,x);q=qs*ss*(1-ss)
        return base+q,ph,layers,tr
    for k in range(1,r+1):
        for _ in range(30 if r<4 else 4):
            base=proj([F(rng.randrange(2,7),8)for _ in range(2*m)],k-1)
            u=[F(rng.randrange(-4,5),4)for _ in range(2*m)]
            u=[a-b for a,b in zip(u,proj(u,k-1))]
            eps=delta2/4
            x=[a+eps*z for a,z in zip(base,u)]
            ck('actual_near_parent_norm',sq(x,proj(x,k-1),p)<=delta2)
            GX,ph,layers,tr=chain(x);GP,_,_,_=chain(proj(x,k))
            ck('actual_hidden_round_identity',GX==GP)
            ck('actual_high_layers_exactly_truncated',all(a==0 for a in tr[k-1:]) and all(a==1 for a in ph[k-1:]))
    for a in [F(0),F(1)]:
        GX,_,_,_=chain([a]*(2*m));ck('actual_normalized_masks',GX==0)
    # Literal single/multiple-layer transition points, not just flat branches.
    layer_dirs=[]
    for l in range(1,r+1):
        u=[F(1) if (i//(m//ns[l]))%2==0 else F(-1) for i in range(m)]
        layer_dirs.append(u+u)
    u=[F(1)]*m+[-F(1)]*m
    layer_dirs.append([a-b for a,b in zip(u,proj(u,r))])
    for l,u in enumerate(layer_dirs):
        x=[F(1,2)+R*F(3,4)*a for a in u]
        GX,ph,_,_=chain(x)
        ck('literal_single_layer_transition',any(0<a<1 for a in ph))
        if l:
            y=[F(1,2)+R*F(3,8)*a+R*F(3,8)*b for a,b in zip(u,layer_dirs[l-1])]
            GY,ph2,_,_=chain(y)
            ck('literal_two_layer_transition',any(0<a<1 for a in ph2))
    # Actual clone counts, fixed exponent 62 and a uniform integer prefactor.
    Dr=64*r*m*m*(1+384*r**3)**(r-1)
    ai=[int(Dr*a)for a in p];Tc=prod(ai);Nc=3*Dr
    Htheta=delta2.numerator**5;Hphi=K*A.numerator**5
    HF=lcm(*(x.denominator for Mat in [Dp,Dm] for row in Mat for x in row))
    # Extra Dr^62 covers projected density inputs too.
    Cr=Hphi*(Htheta*Dr**18)**5 * HF *Dr**2 * qs.denominator*Dr**2 * (Tc*Dr)**62
    Z=Cr*Nc**62
    for _ in range(16 if r<4 else 3):
        x=[F(rng.randrange(3*a+1),3*a)for a in ai]
        GX,_,layers,_=chain(x)
        for z in layers:ck('actual_squared_layer_common_denominator',(z*Dr**3*(Tc*Nc)**2).denominator==1)
        ck('actual_uniform_integer_value_scaling',(GX*Z).denominator==1 and 0<=GX*Z<=Z)
        for k in range(1,r+1):
            GP,_,_,_=chain(proj(x,k));ck('actual_integer_artificial_scaling',(GP*Z).denominator==1 and 0<=GP*Z<=Z)
    return dict(r=r,visible_types=m,levels=ns,gap_numerator=str(gap.numerator),gap_denominator=str(gap.denominator),planted=str(planted),coarse_bound=str(cap))

cases=[controls(r) for r in range(1,7)]
for K in [1,2,5,17]:
    R=F(3,8);lo=R**2/F(2**K)
    for j in range(K):
        a=lo*2**j
        for u in range(33):
            s=a*(1+F(u,32));v,d,dd=switch(s,R,K,True)
            ck('rational_cutoff_value_and_monotonicity',0<=v<=1 and d<=0)
            ck('rational_cutoff_scaled_derivative',abs(s*d)+abs(s*s*dd)<=F(64,K))
            if u in [0,32]:ck('rational_cutoff_C2_junction',d==0 and dd==0)
for d in [F(1,64),F(3,128),F(7,13),F(123,1<<99)]:
    for u in range(97):
        z=d*F(u,32);v,first,second=theta(z,d,True)
        ck('theta_actual_range_and_monotonicity',0<=v<=z and z-v<=2*d and 0<=first<=5)
        ck('theta_actual_scaled_second_derivative',abs(z*second)<=100)
        if u==32:ck('theta_lower_C2_junction',v==0 and first==0 and second==0)
        if u==64:ck('theta_upper_C2_junction',v==z and first==1 and second==0)
# Conditional hypergeometric distribution, exact means, no approximation to oracle equality.
for N in range(1,36):
    for n in range(1,N+1):
        for t in range(N+1):
            mass=0;mean=0
            for k in range(max(0,n-(N-t)),min(n,t)+1):
                w=comb(t,k)*comb(N-t,n-k);mass+=w;mean+=w*k
            ck('exact_hypergeometric_mass',mass==comb(N,n))
            ck('exact_conditional_parent_density',F(mean,mass*n)==F(t,N))
print(json.dumps({'cases':cases,'checks':dict(sorted(checks.items())),'total_exact_comparisons':sum(checks.values()),'scope':'binary quantitative rational construction, hierarchical positivity and gap lower, exact weighted gradient/cut, bounded-degree ordered masks, actual uniform integer scaling and nested equalities; analytic uniform Hessian/probability in proof'},sort_keys=True,indent=2))
