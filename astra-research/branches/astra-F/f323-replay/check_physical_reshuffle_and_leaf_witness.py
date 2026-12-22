from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(B/'f316-replay'),str(B/'f295-replay')]
from check_signed_DPS_atom_and_twirl import load,norm
from check_strassen_valuation import U,V,C

def school(m,k,n):
    def ei(size,j):return [Q(i==j)for i in range(size)]
    return [(ei(m*k,i*k+h),ei(k*n,h*n+j),ei(n*m,j*m+i))
            for i,h,j in product(range(m),range(k),range(n))]

def cert(T,m,k,n):
    H=list(product(range(m),range(k),range(n)))
    def val(t,a,b):
        i,h,j=a;ii,hh,jj=b
        u,v,w=t
        return u[i*k+hh]*v[h*n+jj]*w[j*m+ii]
    for a,b in product(H,repeat=2):
        assert sum(val(t,a,b)for t in T)==int(a==b)
    ss=[sum(val(t,a,a)for a in H)for t in T]
    assert sum(ss)==len(H)
    ats=[norm(u)*norm(v)*norm(w)for u,v,w in T]
    assert all(x*x<=y for x,y in zip(ss,ats))
    best=max(range(len(T)),key=lambda i:ats[i])
    u,v,w=T[best]
    # Choose unnormalized A=u and B=v and perturb only the best scalar leaf.
    # Error/(u_round*||A||*||B||), squared, is exactly this ratio.
    eps=Q(1,1024)
    d=[eps*norm(u)*norm(v)*x for x in w]
    assert norm(d)/(eps*eps*norm(u)*norm(v))==ats[best]
    # Rank-one top truncations for a matched term are physical rank-one projectors.
    E=school(m,k,n)[0]
    assert sum(bool(val(E,a,b))for a,b in product(H,repeat=2))==1
    return dict(shape=[m,k,n],R=len(T),D=len(H),checks=len(H)**2,trace=str(sum(ss)),best_leaf_squared=str(ats[best]))

def matched_product_fixture():
    a=[Q(3,5),Q(4,5)];b=[Q(5,13),Q(12,13)];c=[Q(8,17),Q(15,17)]
    vec=lambda r,s:[x*y for x in r for y in s]
    X=vec(vec(a,b),c)
    U=vec(a,b);V=vec(b,c);W=vec(c,a)
    assert norm(U)==norm(V)==norm(W)==norm(X)==1
    for i,k,j,ii,kk,jj in product(range(2),repeat=6):
        assert U[2*i+kk]*V[2*k+jj]*W[2*j+ii]==X[4*i+2*k+j]*X[4*ii+2*kk+jj]
    # Explicit test that an unrelated sign choice is exposed by a rank-one chain.
    E=[1,0,0,0];F=[0,0,0,1];I=[1,0,0,1]
    aa=[Q(3,5),Q(-4,5)];bb=[Q(5,13),Q(12,13)];cc=[Q(8,17),Q(15,17)]
    dot=lambda x,y:sum(a*b for a,b in zip(x,y))
    assert dot(E,vec(aa,bb))*dot(I,vec(bb,cc))*dot(F,vec(cc,aa))<0
    return 64

print(json.dumps(dict(status='PASS',base=[cert(list(zip(U,V,C)),2,2,2),cert(load(),4,4,4),
                                         cert(school(2,3,4),2,3,4),cert(school(1,5,3),1,5,3)],
                      matched_projector_entries=matched_product_fixture()),indent=2))
