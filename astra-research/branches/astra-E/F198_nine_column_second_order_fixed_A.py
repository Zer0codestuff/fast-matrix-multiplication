"""Cokernel quadrics for the fixed-first-factor rank-63 decomposition modulo a good prime."""
from collections import defaultdict,Counter
from itertools import product,combinations_with_replacement
from pathlib import Path
import json,time,sys
from flint import nmod_mat,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F193_nine_column_exact_tangent_lift import jac_columns
from F40_cross_group_rank_substitution import cols,rows,null
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def add(Q,D,n):
    if not D:return Q
    return nmod_mat(Q.nrows(),Q.ncols()+len(D),[z for i in range(Q.nrows())for z in [*[int(Q[i,j])for j in range(Q.ncols())],*[m.get(i,0)%n for m in D]]],n)
def pv(M):
    R,r=M.rref();return [next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
def run(path,prime):
    t0=time.perf_counter();J=json.loads(Path(path).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(f);T=unpack(q,V)
    d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=n0*n;K=fmpq_mat(N,len(J['tangent']))
    for j,U in enumerate(J['tangent']):
       for i,z in U:K[i,j]=z
    ids=[[g*n0+i for g in range(n)for i in range(k,k+a)]for k,a in zip((0,d[0],d[0]+d[1]),d,strict=True)]
    A0=rows(K,ids[0]);Z=null(A0)
    # Interleave the last two factor blocks termwise.
    off=d[1]+d[2];I=[g*n0+i for g in range(n)for i in range(d[0],n0)];VV=rows(K,I)*Z
    print('fixed A tangent',VV.nrows(),VV.ncols(),flush=True)
    mod=lambda q:(int(q.numerator)*pow(int(q.denominator),-1,prime))%prime
    R=[[[(i,mod(w))for i,w in enumerate(A.entries())if w]for A in S]for S in T]
    G=[]
    for i,j in product(range(q[2]),repeat=2):
       M={}
       for g,W in enumerate(R):
          for a,w in W[1]:
             if a%q[2]==i:M[g*off+(a//q[2])*q[2]+j]=w
          for a,w in W[2]:
             if a//q[0]==j:M[g*off+d[1]+i*q[0]+a%q[0]]=-w
       G.append(M)
    C=defaultdict(list)
    for i,W in enumerate(T):
       a=next(z for z in W[0].entries()if z);C[tuple((W[0]/a).entries())].append((i,a))
    for L in C.values():
      for (i,s),(j,t) in product(L,repeat=2):
         k=mod(t/s);C0={**{i*off+a:k*w%prime for a,w in R[j][1]},**{j*off+d[1]+a:(-w)%prime for a,w in R[i][2]}}
         G.append(C0)
    F=nmod_mat(VV.nrows(),len(G)+VV.ncols(),[z for i,x in enumerate(VV.tolist())for z in [*[m.get(i,0)%prime for m in G],*[mod(q)for q in x]]],prime)
    piv=pv(F);S=[i-len(G) for i in piv if i>=len(G)];gg=len(piv)-len(S)
    print('gauge generators',len(G),'gauge rank',gg,'complement',S,flush=True)
    assert len(piv)==VV.ncols()
    L=[cols(VV,[k]).entries()for k in S]
    Sparse=[]
    for X in L:
        List=[]
        for g in range(n):
           List.append(([(i,mod(z))for i,z in enumerate(X[g*off:g*off+d[1]])if z],[(i,mod(z))for i,z in enumerate(X[g*off+d[1]:(g+1)*off])if z]))
        Sparse.append(List)
    V,Jcol=jac_columns(q,T);Jcol=[Jcol[i]for i in I]
    ixc=list(combinations_with_replacement(range(len(S)),2));W=[]
    for i,j in ixc:
       u=defaultdict(int)
       for g,W0 in enumerate(R):
           B,D=Sparse[i][g];C,E=Sparse[j][g]
           for X,Y in [(B,E)]+([(C,D)]if i!=j else []):
              for (x,a),(y,b),(z,c) in product(W0[0],X,Y):
                   u[(x*d[1]+y)*d[2]+z]+=a*b*c
       W.append({i:x%prime for i,x in u.items()if x%prime})
    B=nmod_mat(V,len(Jcol)+len(W),prime)
    for j,L in enumerate(Jcol):
       for i,w in L:B[i,j]=mod(w)
    for j,L in enumerate(W):
       for i,w in L.items():B[i,len(Jcol)+j]=w
    K,r=B.nullspace();rank=B.ncols()-r;required=len(Jcol)-VV.ncols()
    tail=nmod_mat(len(W),r,[K[len(Jcol)+i,j]for i in range(len(W))for j in range(r)],prime)
    U=tail.transpose().rref();N=[list(map(int,t))for t in U[0].tolist()[:U[1]]]
    assert rank==required+len(W)-len(N), (rank,required,len(W),len(N))
    out=dict(source=J['source'],prime=prime,fixed_A_tangent_dim=VV.ncols(),fixed_A_gauge_dimension=gg,complement_rep_ids=S,
             expected_linear_rank=required,augmented_rank=rank,quadric_cokernel_rank=rank-required,
             monomials=ixc,modular_cokernel_null_space=N,
             scope='Fixed first factors, modulo exact local common-factor gauges and global C-coordinate gauge. Appended polarized quadratic vectors to the exact first-order derivative image, with fixed-factor tangent dimensions from F193. Modular rank gain gives a rational cokernel rank lower. No general rank lower; a nonzero mod zero need not lift.')
    (p/f'F198-FIXED-A-SECOND-ORDER-QUADRICS-{prime}.json').write_text(json.dumps(out,indent=2)+chr(10));print({k:v if k!='modular_cokernel_null_space'else len(v)for k,v in out.items()},time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521)
