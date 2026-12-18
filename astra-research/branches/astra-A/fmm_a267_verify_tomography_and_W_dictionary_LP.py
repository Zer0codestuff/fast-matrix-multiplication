"""Audit fixed-output tomographic witnesses and bound arbitrary multiplicity of existing W directions."""
from fmm_a190_verify_unrestricted_packet_and_helpers import *
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from fractions import Fraction as F

def rank(xs):
 J={}
 for x in xs:incl(J,x)
 return len(J)

def mat(V,Y,N):
 W=[0]*N;u=0
 for j,s in enumerate(V):
   if (Y>>j)&1:u^=s
   if (Y>>j)&1:W=[a^b for a,b in zip(W,M[j])]
 return u,W

def main():
 p=argparse.ArgumentParser();p.add_argument('single',type=Path);p.add_argument('pair_log',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.single.read_bytes());T=json.loads(Path(Z['source']).read_bytes());
 D=Z['selected_raw_coordinates'];m,n,k=map(len,D);R=len(T['u'])-275;X=[np.array([[int(row[j])&1 for j in q] for row in T[h][275:]],dtype=np.int64) for h,q in zip('uvw',D)];
 W=[sum(int(X[2][i,j])<<i for i in range(R)) for j in range(k)];S=np.einsum('ri,rj,rk->kij',*X,optimize=False)&1;M=[tuple(sum(int(w)<<j for j,w in enumerate(v)) for v in U) for U in S];
 def mat(x):
    z=0;p=[0]*m
    for i,w in enumerate(W):
        if x>>i&1:z^=w;p=[u^v for u,v in zip(p,M[i])]
    return z,p
 H={};C=[0]*R;Y=[];
 for v,q,r in Z['tight_functionals']:
    s,M0=mat(v);assert s==q and rank(M0)==r==q.bit_count();H[s]=[v,0,0]
 for w in a.pair_log.read_text().splitlines():
    if not w.startswith('pair '):continue
    q,p0,s,r,k0=map(int,w.split()[1:]);u,A=mat(q);v,B=mat(p0);mat0=[a|(b<<n) for a,b in zip(A,B)] if k0==0 else A+B
    assert u|v==s and rank(mat0)==r==s.bit_count();H[s]=[q,p0,k0];Y.append([q,p0,s,r,k0]);
 for s in H:
    for i in range(R):
        if s>>i&1:C[i]|=s
 assert all(C[i]>>i&1 for i in range(R))
 P=sorted(H);B=np.array([[s>>i&1 for i in range(R)] for s in P],dtype=np.int64);b=np.array([s.bit_count() for s in P],dtype=np.int64)
 # Relaxed slot multiplicities are real; fractional dual weights are certified by a safe downward rounding to exact rational.
 o=linprog(-b,A_ub=B.T,b_ub=np.ones(R),bounds=(0,None),method='highs',options={'time_limit':6});U=None;v=None;N=None
 if o.success:
    U=[max(0,int(np.floor(x*1_000_000))) for x in o.x]; assert all(s<=1_000_000 for s in B.T@np.array(U,dtype=np.int64));v=int(b@U)
    if v<=37_000_000:
        t=milp(c=np.ones(R),integrality=np.ones(R),bounds=Bounds(0,R),constraints=[LinearConstraint(B,b,np.inf)],options={'time_limit':7});
        N=dict(status=int(t.status),candidate=None if t.x is None else list(map(int,np.rint(t.x))),numerical_lower=getattr(t,'mip_dual_bound',None))
        if N['candidate'] is not None:assert np.all(B@N['candidate']>=b)
 P0=[(i,j) for i in range(R) for j in range(i+1,R) if not(C[i]>>j&1)]
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],raw_coordinates=D,verified_single_count=len(Z['tight_functionals']),verified_pair_witnesses=len(Y),
    unique_tight_supports=len(H),slots_proved_essential_with_fixed_assignment=R,uncovered_pairs= [[i+275,j+275] for i,j in P0],
    arbitrary_multiplicity_dual=None if U is None else dict(exact_rational_bound=[v,1000000],weighted_witnesses=[dict(support=s,coeff=U[i],form=H[s]) for i,s in enumerate(P) if U[i]]),
    arbitrary_multiplicity_integer_solver=N,scope='Every given slot is essential under the assigned fixed W. If the rational dual bound is >37, arbitrary repeated choices of the original W directions also need at least 38 active products. Rank certificates over F2; no restriction on the alternative U,V integer factors.'),q,indent=2);q.write('\n')
 print(dict(unique_supports=len(H),pair_witnesses=len(Y),fixed_essential=R,uncovered_pairs=len(P0),fractional_multiplicity_lower=v and v/1e6,integer=N),flush=True)
if __name__=='__main__':main()
