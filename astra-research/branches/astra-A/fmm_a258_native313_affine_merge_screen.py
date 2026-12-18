"""Exact rational screening for deletions and rank-reducing merges in the fixed-W affine slice."""
from fmm_a255_full_tangent_ternary_integer_search import *
from itertools import combinations

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('tangent',type=Path);p.add_argument('out',type=Path);p.add_argument('--bound',type=int,default=2);a=p.parse_args()
 Z=json.loads(a.seed.read_bytes());T=[np.array(Z[k],dtype=np.int64) for k in ('u','v','w')];F=json.loads(a.tangent.read_bytes())['local_fixed_W_orbit_support_generators'];n=len(F);m=Z['m'];r=38;base=m-r;D=[v.shape[1] for v in T];L=[np.zeros((m,D[k],n),dtype=np.int64) for k in (0,1)];off=r*D[0]
 for j,V in enumerate(F):
    for i,c in V:
        k=0 if i<off else 1;o=i if k==0 else i-off;t,u=divmod(o,D[k]);L[k][base+t,u,j]=c
 # All originals and any allowed candidate are in x(T)+Kλ. Linear constraints only below.
 def setup(k,i,j=None,num=1,den=1):
    if j is None:return L[k][i],-T[k][i]
    return den*L[k][i]-num*L[k][j],num*T[k][j]-den*T[k][i]
 def consistent(E):
    P=[];b=[]
    for A,x in E:
       M=np.any(A!=0,axis=1)
       if np.any(x[~M]):return False,0
       P.extend(A[M].tolist());b.extend(x[M].tolist())
    if not P:return True,0
    r=fmpz_mat(P).rank();s=fmpz_mat([u+[v] for u,v in zip(P,b)]).rank();return r==s,r
 K=[];H=Counter();e=0
 for k in (0,1):
    for i in range(base,m):
        H['zero'][k] if False else None
        q,r0=consistent([setup(k,i)]);H['zero_tests']+=1
        if q:K.append(dict(kind='zero_factor',slots=[i],axis=k,rank=r0))
 ratio=[(p,q) for p in range(-a.bound,a.bound+1) if p for q in range(1,a.bound+1) if math.gcd(abs(p),q)==1]
 for i in range(m):
    for j in range(max(base,i+1),m):
       v,w=T[2][i],T[2][j];z=0
       for t in (1,-1):
          if np.array_equal(v,t*w):z=t;break
       # Once a pair shares W, a single additional matching direction suffices. Otherwise require both U and V matches.
       S=[[],[]]
       for k in (0,1):
           for u,d in ratio:
               E=setup(k,i,j,u,d);H['single_axis_prefilters']+=1
               P=np.any(E[0]!=0,axis=1)
               if np.any(E[1][~P]):continue
               q,r0=consistent([E]);
               if q:
                   H['single_axis_affine_possible']+=1;S[k].append((u,d,E))
                   if z:K.append(dict(kind='shares_W_plus_one_mode',slots=[i,j],axis=k,ratio=[u,d],W_ratio=z,rank=r0))
       if z:continue
       for p,q in product(*S):
           H['two_axis_affine_tests']+=1;ok,r0=consistent([p[2],q[2]])
           if ok:K.append(dict(kind='shares_U_and_V',slots=[i,j],ratios=[p[:2],q[:2]],rank=r0))
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),tangent_basis=str(a.tangent),active_rows=list(range(base,m)),bounded_ratios=ratio,counts=H,affine_feasible=K,
    scope='Complete rational linear feasibility within this exact fixed-W affine tangent coset for a zero factor or pairwise projective equality with at least one active product. Ratios are exhaustive at bounds 1 or 2. Affine feasibility is necessary, not a sufficient exact factorization. Arbitrary projected-product dependencies are not ruled out.'),q,indent=2);q.write('\n')
 print(dict(counts=H,affine_feasible=len(K),first=K[:10]),flush=True)
if __name__=='__main__':main()
