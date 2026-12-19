"""Exact extraction of matrix-multiplication decompositions at rational degeneration poles."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,sha,ys
from F201_whole_pivot_pencil_transfers import pencil
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def reverse(P,k):
    return fmpq_poly([P[k-i]for i in range(k+1)])
def extract(P,Q,a):
   # Returns Laurent coefficients of powers 0,-1,... with consistent degree.
   if a is None:
      m=max(P.degree(),Q.degree());A,B=reverse(P,m),reverse(Q,m)
   else:
      X=fmpq_poly([a,1]);A,B=P(X),Q(X)
   e=next(i for i,w in enumerate(B.coeffs())if w)
   # numerator terms consumed to degree e, denominator coefficients e upward
   C=[]
   for i in range(e+1):
      C.append((A[i]-sum(C[j]*B[e+i-j]for j in range(i)))/B[e])
   return C[::-1]

def run(path,maxcand):
   J=json.loads(Path(path).read_text());q=(3,3,9);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V0=exported(f);T=unpack(q,V0);assert check_q(q,T);n=len(T);d=[q[k]*q[(k+1)%3]for k in range(3)];A,B,C=d;off=B+C
   As=[U[0].entries()for U in T];W=[];G=defaultdict(list);N=[]
   for i,l in enumerate(As):
      s=next(x for x in l if x);W.append(s);A0=T[i][0]/s;N.append(A0);G[tuple(A0.entries())].append(i)
   Groups=list(G.values());U=fmpq_mat([[N[x[0]].entries()[j] for x in Groups]for j in range(d[0])])
   Original=[]
   for g in Groups:
      P=fmpq_mat(B,C)
      for j in g:P+=fmpq_mat([[W[j]*x*y for y in T[j][2].entries()]for x in T[j][1].entries()])
      Original.append(P)
   t0=time.perf_counter();D=[];best=n
   for entry in J['records']:
      if not entry.get('families_verified'):continue
      D0=fmpq_poly([fmpq(w)for w in entry['denominator']]);W0=[]
      for X in entry['B']:
         v=[fmpq(0)]*(max([i for i,w in X]+[-1])+1)
         for i,w in X:v[i]=fmpq(w)
         W0.append(fmpq_poly(v))
      M=[]
      for g in Groups:
         P=[]
         for i,j in product(range(B),range(C)):P.append(sum((W[k]*W0[k*off+i]*W0[k*off+B+j]for k in g),fmpq_poly()))
         M.append(P)
      Q=D0*D0;poles=[z for z,w in Q.roots()]+[None];e0=Q.degree()
      for a in poles:
         R={}
         for i,X in enumerate(M):
            Y=[extract(P,Q,a)for P in X]
            m=max(map(len,Y))
            for k in range(m):
               R.setdefault(k,{})[i]=fmpq_mat([[Y[x*C+y][k]if k<len(Y[x*C+y])else 0 for y in range(C)]for x in range(B)])
         G0=[R[0][i]for i in range(len(Groups))];S={k:[X.get(i,fmpq_mat(B,C))for i in range(len(Groups))]for k,X in R.items() if k and any(any(A.entries())for A in X.values())}
         for F in [[R[0][i]-Original[i]for i in range(len(Groups))],*S.values()]:
            F0=fmpq_mat([A.entries()for A in F])
            assert U.ncols()==F0.nrows(),(U.nrows(),U.ncols(),F0.nrows(),F0.ncols(),len(F),len(Groups))
            # Columns are flattened group variations; the scalar-A matrix acts on the group index.
            assert not any((U*F0).entries())
         axes=list(S);moves=[tuple([0]*len(axes))]
         if axes:
           # Monomial axes and exact rank-break keys; then a small signed joint grid.
           X0=[{fmpq(-2),fmpq(-1),fmpq(0),fmpq(1),fmpq(2)}for ax in axes]
           for j,k in enumerate(axes):
              for m,p0 in zip(G0,S[k],strict=True):
                 _,v=pencil(m,p0);X0[j].update(v)
           for t in product(*map(sorted,X0)):
              if len(moves)>=maxcand:break
              moves.append(t)
         vals=[];seen=set();vbest=None
         for x in moves:
           if x in seen:continue
           seen.add(x);M0=G0[:]
           for j,k in enumerate(axes):
              if x[j]:M0=[A+x[j]*B0 for A,B0 in zip(M0,S[k],strict=True)]
           cap=sum(M.rank()for M in M0)
           if vbest is None or cap<vbest:
              vals.append(dict(rank=cap,finite_part_constants=list(map(str,x)),group_ranks=[A.rank()for A in M0]));vbest=cap
           if cap<best:
              V,Z=shape_back(q,M0,Groups,N);assert check_q(V,unpack(V,Z))
              name=f'3x3x9_m{cap}_Q_F222-laurent-finite-part.txt.gz';vals[-1]['archive']=name;vals[-1]['sha']=put(p/name,V,cap,iter(Z));best=cap;print('physical',vals[-1],flush=True)
         out=dict(tangent_id=entry['tangent_id'],pole='infinity' if a is None else str(a),polar_orders=axes,candidates=len(seen),rank_ledgers=vals);D.append(out);print(out['tangent_id'],out['pole'],out['polar_orders'],out['candidates'],[z['rank']for z in vals],flush=True)
   (p/'F222-C411-GROUPED-LAURENT-FINITE-PART.json').write_text(json.dumps(dict(records=D,best_product_count=best,source=J['source'],seconds=time.perf_counter()-t0,scope='At each rational pole or infinity of an exact F207 family, the constant Laurent coefficient retains the target tensor; all polar coefficients sum to zero. Exact finite grid or pencil-break addbacks, not an all-parameter rank bound.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 300)
