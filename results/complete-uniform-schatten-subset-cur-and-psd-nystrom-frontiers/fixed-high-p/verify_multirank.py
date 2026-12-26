#!/usr/bin/env python3
"""Additional exact multirank controls, preserving all predecessor fixtures."""
from pathlib import Path
src=Path(__file__).with_name('verify.py').read_text()
exec(src.split('# Actual principal derivative descent')[0])
def independent(a,cols):
    keep=[]
    for j in cols:
        bank=col(a,keep+[j])
        try: inv(mm(T(bank),bank))
        except StopIteration: continue
        keep.append(j)
    return keep
for n,r,b,z,zeros in [(12,2,8,2,0),(12,2,8,3,2),(14,3,12,5,4),(12,2,8,7,5)]:
    v=orth(n,300+z);tail=[F(j%3+1,4) for j in range(n-r-zeros)]+[F(0)]*zeros
    D=diag([x*x for x in tail]);S=pnormcov(D,z);L=F(1,32);W=plus(power(D,z-1),diag([L**(z-1)]*(n-r)))
    ck('multi_L_guard',n*L**z<=S,(n,r,z))
    wd=[W[i][i]*D[i][i] for i in range(n-r)]
    tstar=32*sum(wd)/b;M=F(1)
    while M*M<16*(tstar+max(wd)):M*=2
    B0=mm(diag([M]*r+tail),v);J=diag([F(1)]*r+[W[i][i] for i in range(n-r)])
    K=mm(mm(T(B0),J),B0);lam=[M*M]*r+wd
    I=spectral_select(K,lam,r,b,tstar,z)
    I0=independent(B0,I)
    ck('multi_actual_basis_range',r<=len(I0)<=len(I),(n,r,b,z,zeros,len(I0)))
    bc=col(B0,I0);g=mm(mm(T(bc),J),bc);E=cut(eye(n),range(n),range(r))
    coeff=mm(inv(g),mm(T(bc),E));y=mm(bc,coeff);Te=cut(y,range(r),range(r))
    ck('multi_top_inverse_guard',psd(sub(Te,diag([1-tstar/(M*M)]*r))),(r,z))
    coeff=mm(coeff,inv(Te));y=mm(bc,coeff)
    ck('multi_exact_top_match',cut(y,range(r),range(r))==eye(r),(r,z))
    lead=[F(11+j) for j in range(r)];actual=mm(diag(lead+tail),v)
    Y=mm(diag([a/M for a in lead]+[F(1)]*(n-r)),scale(y,M))
    X=mm(Y,cut(v,range(r),range(n)))
    X2=mm(mm(col(actual,I0),scale(coeff,M)),cut(v,range(r),range(n)))
    ck('multi_actual_span_identity',X==X2,(r,z))
    err=sub(actual,X);cov=mm(err,T(err));yy=cut(Y,range(r,n),range(r));G=mm(yy,T(yy))
    ck('multi_literal_covariance',cov==[[F(0) if i<r or j<r else D[i-r][j-r]+G[i-r][j-r] for j in range(n)] for i in range(n)],(r,z))
    alpha=2*tstar;beta=alpha/L**(z-1);M0=plus(D,diag([beta]*(n-r)))
    ck('multi_weighted_error_order',psd(sub(scale(inv(W),alpha),G)),(r,z))
    ck('multi_G_rank_bound',len(independent(G,range(n-r)))<=r,(r,z))
    h=math.ceil(F(z-1,2))
    for u in [F(1,4),F(1)]:
        B=plus(M0,scale(G,u));p=eye(n-r);const=F(1)
        for j in range(h):
            term=mm(mm(power(M0,j),G),power(inv(M0),j+1))
            ck('multi_weighted_shift_bound',psd(sub(diag([F(4)**j]*(n-r)),mm(T(term),term))),(r,z,j,u))
            p=mm(p,plus(eye(n-r),scale(term,u)));const*=1+2**j
        ck('multi_graph_norm_telescope',p==mm(power(B,h),power(inv(M0),h)),(r,z,u))
        ck('multi_graph_norm_power_order',psd(sub(scale(W,const**2*(beta/L)**(z-1)),power(B,z-1))),(r,z,u))
        ck('multi_derivative_guard',tr(mm(power(plus(D,scale(G,u)),z-1),G))<=const**2*alpha*r*(beta/L)**(z-1),(r,z,u))
    ck('multi_actual_power_bound',pnormcov(plus(D,G),z)<=S+z*const**2*r*beta**z,(r,z))
print(json.dumps({'controls':dict(sorted(C.items())),'evidence_sha256':digest.hexdigest()},sort_keys=True,indent=2))
