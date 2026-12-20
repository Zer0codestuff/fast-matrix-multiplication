"""Look for exact second-order obstructions moving the first factor of the c411 decomposition."""
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F193_nine_column_exact_tangent_lift import jac_columns
from F40_cross_group_rank_substitution import cols
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def pv(M):
    R,r=M.rref();return [next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
def run(lift,chart,prime):
    t0=time.perf_counter();J=json.loads(Path(lift).read_text());q=tuple(J['shape']);F0=json.loads(Path(chart).read_text())['records'][-1]
    F=F0['surfaces'][0];src=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,L=exported(src);T=unpack(q,L)
    d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=n0*n;O=[0,d[0],d[0]+d[1],n0]
    mod=lambda q:(int(q.numerator)*pow(int(q.denominator),-1,prime))%prime
    R=[[[(i,mod(w))for i,w in enumerate(A.entries())if w]for A in S]for S in T]
    Z=[];same=[]
    for j,d0 in enumerate(q):
       for u,v in product(range(d0),repeat=2):
          h0={}
          for h,W in enumerate(R):
             k=(j-1)%3;q0=q[(j+1)%3]
             for a,x in W[j]:
                if a//q0==v:h0[n0*h+O[j]+u*q0+a%q0]=x
             for a,x in W[k]:
                if a%d0==u:h0[n0*h+O[k]+a//d0*d0+v]=-x
          Z.append(h0)
    for h,W in enumerate(R):
       for j in range(2):Z.append({**{n0*h+O[j]+a:x for a,x in W[j]},**{n0*h+O[2]+a:-x for a,x in W[2]}})
    C=defaultdict(list)
    for i,W in enumerate(T):
       a=next(z for z in W[0].entries()if z);C[tuple((W[0]/a).entries())].append((i,a))
    for L0 in C.values():
       for (i,s),(j,t) in permutations(L0,2):
          k=mod(t/s);g={**{i*n0+O[1]+a:k*w%prime for a,w in R[j][1]},**{j*n0+O[2]+a:(-w)%prime for a,w in R[i][2]}}
          same.append(g);Z.append(g)
    dg=len(Z)
    den={tuple(a):fmpq(w)for a,w in F['denominator']};P=[{tuple(a):fmpq(w)for a,w in U}for U in F['numerators']];null=(0,)*7
    H=[]
    for i in range(7):
       e=tuple(int(i==j)for j in range(7));z=den.get(e,0)
       D={}
       for j,L0 in enumerate(P):
          a=L0.get(e,0)-z*L0.get(null,0)
          if a:D[(j//(d[1]+d[2]))*n0+O[1]+j%(d[1]+d[2])]=mod(a)
       Z.append(D);H.append(D)
    C0=dg+len(H)
    X=[{i:mod(fmpq(w))for i,w in U}for U in J['tangent']];Z+=X
    M=nmod_mat(N,len(Z),[z.get(i,0)%prime for i in range(N)for z in Z],prime);a=pv(M)
    gg=sum(i<dg for i in a);p0=sum(i<C0 for i in a);B=[i-C0 for i in a if i>=C0];assert len(a)==len(J['tangent']) and len(B)==len(a)-p0
    print('full tangent',len(a),'full-gauge',gg,'with actual fixedA chart',p0,'selected transversals',B,flush=True)
    rep=[X[i]for i in B]
    def supports(v):
       O0=[[[]for j in range(3)]for i in range(n)]
       for i,w in v.items():
          g,k=divmod(i,n0);axis=max(j for j in range(3)if O[j]<=k)
          O0[g][axis].append((k-O[axis],w%prime))
       return O0
    def quadratic(V):
       v0=supports(V);W=defaultdict(int)
       for g,L in enumerate(v0):
          for a,b in combinations(range(3),2):
             z=3-a-b;K=L[:];K[z]=R[g][z]
             for (i,u),(j,v),(k,w) in product(*K):W[(i*d[1]+j)*d[2]+k]+=u*v*w
       return {i:x%prime for i,x in W.items()if x%prime}
    def add(u,v):
       X=u.copy()
       for i,z in v.items():X[i]=(X.get(i,0)+z)%prime
       return X
    Q=[quadratic(v)for v in rep];L=[['transverse',i]for i in B]
    for i,j in combinations(range(len(rep)),2):Q.append(quadratic(add(rep[i],rep[j])));L.append(['transverse_pair',B[i],B[j]])
    for i,v in enumerate(rep):
       for j,g in enumerate(same):
          if j%3!=0:continue
          Q.append(quadratic(add(v,g)));L.append(['transverse_plus_common_pair',B[i],j])
    V,Jcol=jac_columns(q,T);J0=nmod_mat(V,len(Jcol)+len(Q),prime)
    for j,L0 in enumerate(Jcol):
       for i,w in L0:J0[i,j]=mod(w)
    for j,L0 in enumerate(Q):
       for i,w in L0.items():J0[i,len(Jcol)+j]=w
    K,r=J0.nullspace();rank=J0.ncols()-r;required=len(Jcol)-len(J['tangent'])
    tail=nmod_mat(len(Q),r,[K[len(Jcol)+i,j]for i in range(len(Q))for j in range(r)],prime)
    Y,z=tail.transpose().rref();N0=[list(map(int,t))for t in Y.tolist()[:z]]
    assert rank==required+len(Q)-z
    obstructed=[]
    for i,l in enumerate(L):
       t=nmod_mat(N0+[[int(j==i)for j in range(len(Q))]],prime)
       if t.rank()>z:obstructed.append(l)
    out=dict(source=J['source'],prime=prime,full_tangent_dimension=len(a),proved_actual_derivative_dimensions=[gg,p0],transverse_ids=B,expected_linear_rank=required,augmented_rank=rank,quadric_cokernel_rank=rank-required,individual_directions=L,obstructed_at_second_order=obstructed,relation_space=N0,seconds=time.perf_counter()-t0,scope='Derivative-complement probes at pinned scheme over a prime of correct linear rank. A modular second-order inconsistency proves rational inconsistency because the first-order rank agrees over Q and mod p. Actual 287-dimensional smoothness not implied if all finite probes lift.')
    (p/f'F235-C411-FULL-SECOND-ORDER-OBSTRUCTIONS-{prime}.json').write_text(json.dumps(out,indent=2)+chr(10));print({k:v if k not in ('relation_space','individual_directions')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3])if len(sys.argv)>3 else 65521)
