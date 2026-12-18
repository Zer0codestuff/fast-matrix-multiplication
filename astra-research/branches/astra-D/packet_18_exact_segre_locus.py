"""Reconstruct and prove uniqueness of the p-adic Segre lifts in the rational B pair image."""
from pathlib import Path
import math,json
import numpy as np
from sympy import Matrix, Rational
from packet_18_saturated_segre_lifts import P,smith

def reconstruct(a,N):
    x,y=N,a;u,v=0,1;b=math.isqrt(N//2)
    while abs(y)>b:
        k=x//y;x,y=y,x-k*y;u,v=v,u-k*v
    if not v or abs(v)>b or math.gcd(y,v)!=1 or math.gcd(v,N)!=1 or (y-a*v)%N:
        return None
    return Rational(y,v)

def ev(p,M):return int(p.p)*pow(int(p.q),-1,M)%M

def v3(n):
    n=abs(int(n));assert n;r=0
    while n%3==0:n//=3;r+=1
    return r

if __name__=='__main__':
    Z=P.ZZ;F=np.transpose(Z,(1,2,0)).reshape(Z.shape[1],-1)
    w,B,C=smith(F.T.tolist())
    R=len(w);n,m=Z.shape[2],Z.shape[0]
    mats=[Matrix(n,m,x) for x in B]
    data=json.load(open('packet_18_saturated_segre_lifts_deep_result.json'))[0]['p3_projective_lifts']
    out=[]
    for row in data:
        if not row['projective_lifts']:continue
        N=3**len(row['counts'])
        sols=[]
        j=next(i for i,v in enumerate(row['residue_coeff']) if v)
        for t in row['projective_lifts']:
            w=[reconstruct(a,N) for a in t]
            if any(x is None for x in w): continue
            U=sum((a*M for a,M in zip(w,mats)),Matrix.zeros(n,m))
            if U.rank()!=1:continue
            sols.append((w,U))
        assert len(sols)==1,(row,sols)
        w,U=sols[0]
        u,b=next((i,k) for i in range(n) for k in range(m) if U[i,k] and ev(U[i,k],3))
        J=[]
        for i,k in ((i,k) for i in range(n) if i!=u for k in range(m) if k!=b):
            r=[]
            for M in [M for h,M in enumerate(mats) if h!=j]:
                r.append(M[u,b]*U[i,k]+U[u,b]*M[i,k]-M[i,b]*U[u,k]-U[i,b]*M[u,k])
            J.append(r)
        l=math.lcm(*(int(y.q) for t in J for y in t));assert l%3
        W,*_=smith([[int(y*l) for y in t] for t in J]);assert len(W)==R-1
        e=max(v3(a) for a in W)
        k=e+1
        assert all([a%3**k for a in t]==[ev(x,3**k) for x in w] for t in row['projective_lifts'])
        out.append(dict(residue=row['residue_coeff'],exact_coefficients=[str(x) for x in w],rank=1,
                        jacobian_smith_valuation=[v3(a) for a in W],all_possible_lifts_ball_modulus=3**k,
                        projective_uniqueness='If v3(h)>=k>e, some linearized minor has valuation <=v3(h)+e, while all quadratic terms have valuation >=2v3(h).'))
    O=dict(B_flattening_rank=R,rankone_rational_points=len(out),solutions=out,rational_packet_rank_lower=R+1,
           reason='rank equal to flattening rank requires a rank-one basis of the B-image.')
    assert len(out)==6<R==8
    Path('packet_18_exact_segre_locus_result.json').write_text(json.dumps(O,indent=2)+'\n')
    print(O,flush=True)
