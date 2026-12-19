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
def prepare(path,prime):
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
    return J,T,d,I,VV,S,gg
from fractions import Fraction
from math import lcm
from F193_nine_column_exact_tangent_lift import rr
from F197_rank_two_line_mixed_group_census import cols0

def sparse_terms(X,off,d,n):
    return [(
      [(i,Fraction(str(z)))for i,z in enumerate(X[g*off:g*off+d[1]])if z],
      [(i,Fraction(str(z)))for i,z in enumerate(X[g*off+d[1]:(g+1)*off])if z])for g in range(n)]
def col_convert(Q,V,prime):
    R=nmod_mat(V,len(Q),prime)
    for j,L in enumerate(Q):
        for i,w in L:R[i,j]=w.numerator*pow(w.denominator,-1,prime)%prime
    return R
def rhs(Src,D,k,d,n):
    F=defaultdict(lambda:defaultdict(Fraction))
    for j in range(1,k):
       for I,L in D[j].items():
          for J,R in D[k-j].items():
             ix=tuple(sorted(I+J));W=F[ix]
             for g,A in enumerate(Src):
                for (i,x),(j0,y),(k0,z) in product(A,L[g][0],R[g][1]):
                   W[(i*d[1]+j0)*d[2]+k0]+=x*y*z
    return {i:[(j,w)for j,w in V.items()if w]for i,V in F.items()}
def lift_order(Jcol,V,Q,p,base_rank):
    j=len(Jcol); m=len(Q)
    B=col_convert(Jcol+Q,V,p)
    K,r=B.nullspace();del B
    Tail=nmod_mat(m,r,[K[j+i,t]for i in range(m)for t in range(r)],p)
    a=pv(Tail);assert r-len(a)==j-base_rank
    if len(a)<m:
       R,k=Tail.transpose().rref();N=[list(map(int,t))for t in R.tolist()[:k]]
       return None,dict(aux_rank=m-len(a),rank=base_rank+m-len(a),relation_space=N)
    A=cols0(Tail,a,p).inv();X=nmod_mat(j,m,[K[i,k]for i in range(j)for k in a],p)*A;del K
    VQ=[];dec=0
    for ix,w in enumerate(Q):
       U=[rr(int(X[i,ix]),p)for i in range(j)];D0=[u for u,v in enumerate(U)if v]
       den=lcm(*(x.denominator for x in U),*(x.denominator for k,x in w),*(v.denominator for i in D0 for _,v in Jcol[i]))
       Out=defaultdict(Fraction);Out.update({i:x for i,x in w})
       for i in D0:
          r=U[i]
          for k,v in Jcol[i]:Out[k]+=r*v
       assert not any(Out.values()),(ix,len(D0),den,sum(1 for x in Out.values()if x))
       VQ.append(U);dec+=len(Out)
    return VQ,dict(aux_rank=0,rank=base_rank,replayed_nontrivial_sparse_rows=dec)
def run(path,prime,kmax):
    t0=time.perf_counter();J,T,d,I,VV,S,gg=prepare(path,prime);n=len(T);off=d[1]+d[2]
    A=[[(i,Fraction(str(w)))for i,w in enumerate(W[0].entries())if w]for W in T]
    V,Jcol=jac_columns(tuple(J['shape']),T);Jcol=[Jcol[i]for i in I]
    D={1:{(i,):sparse_terms(cols(VV,[k]).entries(),off,d,n) for i,k in enumerate(S)}}
    info=[dict(order=1,dimension=len(S),gauge_dim=gg)];H0={}
    for k in range(2,kmax+1):
       R=rhs(A,D,k,d,n);C=sorted(R);print('order',k,'monomials',len(C),'rhs supports',sum(map(len,R.values())),flush=True)
       W,E=lift_order(Jcol,V,[R[i]for i in C],prime,len(I)-VV.ncols());v=dict(order=k,monomials=C,**E);info.append(v);print({a:b if a not in ('monomials','relation_space')else len(b)for a,b in v.items()},'seconds',time.perf_counter()-t0,flush=True)
       if W is not None:
         D[k]={i:sparse_terms(L,off,d,n)for i,L in zip(C,W,strict=True)}
         H0[k]=[[(i,str(x))for i,x in enumerate(Y)if x]for Y in W]
       (p/f'F199-FIXED-A-HIGHER-ORDER-LIFT-{prime}.json').write_text(json.dumps(dict(records=info,coefficient_witnesses=H0,source=J['source'],prime=prime,seconds=time.perf_counter()-t0,scope='Formal infinitesimal deformation with fixed original common factors. Exact lifting as far as indicated verified (not convergence, not a smaller algorithm). A nonzero modular cokernel at higher order refers to the displayed lower order choice; lower-order homogenous freedom may matter, unless lower-order obstructions identically vanish and the remaining cross contribution is known to vanish.'),separators=(',',':'))+chr(10))
       if W is None:break
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 3)
