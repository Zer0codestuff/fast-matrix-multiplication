"""Exact ranks and square-ray tests of the structural tangent quadratic forms."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F40_cross_group_rank_substitution import cols,rows,ys
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(lift,obst,cap):
  t0=time.perf_counter();J=json.loads(Path(lift).read_text());Z=json.loads(Path(obst).read_text())
  q,S=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,S)
  d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);O=[0,d[0],d[0]+d[1],n0]
  K=fmpq_mat(n*n0,len(J['tangent']))
  for j,A in enumerate(J['tangent']):
    for i,w in A:K[i,j]=w
  N=K.ncols();Q0=[[A.entries()for A in U]for U in T];f=K.tolist()
  rows0=[tuple(x['coordinate'])for x in Z['structurally_zero_J_rows_with_nonzero_quadratic']]
  if cap:
     rows0+= [t for t in product(*map(range,d))if t not in rows0 and not any(A[i][t[i]] and A[j][t[j]]for A in Q0 for i,j in combinations(range(3),2))]
  res=[];ct=Counter();squares=[]
  allQ=[];uniq=set()
  for a in rows0:
     U=[];E=[]
     for g,Q in enumerate(Q0):
        for i,j in combinations(range(3),2):
           k=3-i-j;w=Q[k][a[k]]
           if not w:continue
           x,y=f[g*n0+O[i]+a[i]],f[g*n0+O[j]+a[j]]
           if not any(x)or not any(y):continue
           U.extend((x,y));E.append(w)
     if not E:ct['zero by missing slopes']+=1;continue
     X=fmpq_mat(U);S=ys(X);r=len(S);Y=cols(X,S)
     B=fmpq_mat(2*len(E),r)
     for i,w in enumerate(E):
        for j in range(r):
           B[2*i,j]=w*Y[2*i+1,j];B[2*i+1,j]=w*Y[2*i,j]
     Q=Y.transpose()*B;rr=Q.rank();ct['rank '+str(rr)]+=1
     if not rr:continue
     # Restriction to S variables retains form rank since lost columns of X are
     # in their column span; for rank one reconstruct the complete linear ray.
     Z0=dict(coordinate=a,contributing_pairs=len(E),support_chart_dims=r,rank=rr,selected_tangent_coordinates=S)
     if rr==1:
        B0=fmpq_mat(2*len(E),N)
        for i,w in enumerate(E):
           for j in range(N):
              B0[2*i,j]=w*X[2*i+1,j];B0[2*i+1,j]=w*X[2*i,j]
        Q1=Y.transpose()*B0
        z=next(w for w in Q1.tolist()if any(w));p0=next(a for a in z if a);z=[a/p0 for a in z]
        Z0['linear_ray']=[(i,str(w))for i,w in enumerate(z)if w];Z0['on_probe_263']=str(z[263]);squares.append(Z0)
        print('square',Z0,flush=True)
     res.append(Z0)
  out=dict(source=J['source'],records=res,squares=squares,rank_histogram=ct,seconds=time.perf_counter()-t0,scope='Quadratic coefficient forms on full Zariski tangent, for rows whose entire Jacobian vanishes structurally. Rank-one yields a linear necessary condition on first derivatives of all arcs, not general rank lower or smoothness of the reduced scheme.')
  (p/f'F237-C411-STRUCTURAL-TANGENT-QUADRICS-cap{cap}.json').write_text(json.dumps(out,indent=2)+chr(10));print(ct,'square count',len(squares),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3])if len(sys.argv)>3 else 0)
