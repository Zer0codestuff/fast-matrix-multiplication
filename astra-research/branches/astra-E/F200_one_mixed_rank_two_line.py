"""Exact projective-line test in the first single-mixed R63 rational fibre."""
from pathlib import Path
import json,time,sys
from itertools import product,permutations
from flint import fmpq_mat,fmpq_poly,fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,ys,replay
from F04_materialize_grouped_outer import put
from F98_exceptional_receiver_cancel import E
from compose_E20_exact_rectangular import permute
from F196_groupwise_row_column_exact_lines import terms_chart,exact_columns,solve_projective,sol,interpolate
from F175_r45_independent_receiver_atlas import p
from F201_whole_pivot_pencil_transfers import pencil
from five_cut_transport import ROOT

def blocks(M,N):
    L,R=rankfactor(M);r=L.ncols();a,b=M.nrows(),M.ncols()
    i,j=ys(L.transpose()),ys(R)
    U=rows(L,i).inv()*rows(E(a),i);V=cols(E(b),j)*cols(R,j).inv()
    X=null(L.transpose()).transpose();Y=null(R)
    return U*N*V,U*N*Y,X*N*V,X*N*Y
def check_mixed(M,N):
    A,B,C,D=blocks(M,N)
    p0=C*B;p1=C*A*B
    return not any(x for R in [D,p0,p1]for x in R.entries())
def gcd_pencil(M,Z):
    X,Y=[blocks(M,D)for D in Z]
    assert not any(w for D in (X[3],Y[3])for w in D.entries())
    F=fmpq_poly();test=[]
    for n in (2,3):
       Val=[]
       for t in range(n+1):
          A,B,C=[a+t*b for a,b in zip(X[:3],Y[:3],strict=True)];Val.append((C*B if n==2 else C*A*B).entries())
       for ix,W in enumerate(zip(*Val,strict=True)):
         if not any(W):continue
         U=interpolate(W);F=F.gcd(U)if F else U;test.append((n,ix,[str(x)for x in U.coeffs()]))
    return F,test

def run(file,mixed_file):
   t0=time.perf_counter();J=json.loads(Path(file).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V0=exported(f);T=unpack(q,V0)
   n0=sum(q[j]*q[(j+1)%3]for j in range(3));n=len(T);Z=fmpq_mat(n*n0,len(J['tangent']))
   for j,A in enumerate(J['tangent']):
      for i,w in A:Z[i,j]=w
   G,N,U,M,V,r0=terms_chart(T,q,Z);rr,cc=M[0].nrows(),M[0].ncols()
   W=json.loads(Path(mixed_file).read_text())['records'][-1];A=fmpq_mat(W['rational_fibre']);assert A.ncols()==2
   g=next(k for k,v in W['selector']if v==2);assert sum(v==2 for k,v in W['selector'])==1
   U0=[exact_columns(B*A,rr,cc)for B in V];D=U0[g];F,tests=gcd_pencil(M[g],D)
   Other=[next(v for k,v in W['selector']if i==k)for i in range(len(G))]
   print('mixed group',g,G[g],'gcd',F,'infinity',check_mixed(M[g],D[1]),'nonzero constraints',len(tests),flush=True)
   rec=[];Xs=[]
   if F:
      Xs=[fmpq_mat([[1],[z]])for z,r in F.roots()]
      if check_mixed(M[g],D[1]):Xs.append(fmpq_mat([[0],[1]]))
   else:
      # Entire projective direction pencil is rank-preserving in the selected cell.
      for i,(M0,N0) in enumerate(zip(M,U0,strict=True)):
         k=Other[i]
         if k==2:continue
         H=M0 if not k else M0.transpose();L,R=rankfactor(H);J0=ys(L.transpose());U1=rows(L,J0).inv();D1=[U1*rows(Z if not k else Z.transpose(),J0)for Z in N0]
         r=L.ncols()
         if r==1:v=sol(fmpq_mat([x.entries()for x in D1]).transpose(),fmpq_mat([[-z]for z in R.entries()]))
         else:
            B=[fmpq_mat([Z.tolist()[t]for Z in D1]).transpose()for t in range(2)];Q=[fmpq_mat([[-z]for z in row])for row in R.tolist()];v=solve_projective(*B,*Q)
         if v is not None:Xs.append(v)
      if not Xs:Xs=[fmpq_mat([[1],[0]])]
   for z in Xs:
      H=[exact_columns(B*A*z,rr,cc)[0]for B in V];assert check_mixed(M[g],H[g])
      assert all(check_mixed(m,d)for m,d in zip(M,H,strict=True))
      W=[pencil(m,d)for m,d in zip(M,H,strict=True)];assert all(k==m.rank()for (k,_),m in zip(W,M,strict=True))
      roots=sorted({t for k,C in W for t in C});print('all finite rank-drop parameters',list(map(str,roots)),flush=True)
      for t in sorted(set(roots+[fmpq(1),fmpq(-1),fmpq(2),fmpq(-2)])):
         MM=[m+t*d for m,d in zip(M,H,strict=True)];replay(U,M,MM);rank=sum(d.rank()for d in MM);a=dict(direction=sha(z),parameter=str(t),rank=rank,rank_exception=t in roots)
         if rank<63:
            Q,P=shape_back(q,MM,G,N);assert check_q(Q,unpack(Q,P));dest=f'3x3x9_m{rank}_Q_F200-rank2-mixed-line.txt.gz';a['archive']=dest;a['sha']=put(p/dest,Q,rank,iter(P))
         rec.append(a)
   (p/'F200-EXACT-FIRST-ONE-MIXED-LINE-FIBRE.json').write_text(json.dumps(dict(source=J['source'],group=g,term_ids=G[g],variation_dimension=A.ncols(),gcd=[str(x)for x in F.coeffs()],infinity=check_mixed(M[g],D[1]),conditions=tests,lines=rec,seconds=time.perf_counter()-t0,scope='First exact feasible row/column-cell with one group marked mixed. Complete projective direction feasibility for this cell. All finite rational rank-drop parameters of each reconstructed line via generic rank minors; no claim of another cell or general rank.'),indent=2)+chr(10));print(rec,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
