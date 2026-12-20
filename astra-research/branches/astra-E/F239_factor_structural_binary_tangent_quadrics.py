"""Exact ranks and square-ray tests of the structural tangent quadratic forms."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from math import isqrt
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
     if rr==2:
        I=next((i,j)for i,j in combinations(range(r),2)if Q[i,i]*Q[j,j]!=Q[i,j]*Q[i,j])
        Q2=rows(cols(Q,I),I);a0,b0,c0=Q2[0,0],Q2[0,1],Q2[1,1]
        d0=b0*b0-a0*c0
        sq=None
        if d0>0:
           rn=isqrt(int(d0.numerator));rd=isqrt(int(d0.denominator))
           if rn*rn==d0.numerator and rd*rd==d0.denominator:sq=fmpq(rn,rd)
        if sq is not None:
           B0=fmpq_mat(2*len(E),N)
           for i,w in enumerate(E):
              for j in range(N):
                 B0[2*i,j]=w*X[2*i+1,j];B0[2*i+1,j]=w*X[2*i,j]
           Qf=rows(Y.transpose()*B0,I);Z=Q2.inv()*Qf;x,y=Z.tolist()
           f0=[u*a0+v*(b0+sq)for u,v in zip(x,y,strict=True)]if a0 else y
           f1=[u*a0+v*(b0-sq)for u,v in zip(x,y,strict=True)]if a0 else [u*(2*b0)+v*c0 for u,v in zip(x,y,strict=True)]
           ray=[]
           for f0 in (f0,f1):
              a0=next(u for u in f0 if u);ray.append(tuple((i,str(w/a0))for i,w in enumerate(f0)if w))
           ray=tuple(sorted(ray))
           Z0['factors']=ray;Z0['on_probe_263']=[dict(x).get(263,'0')for x in ray];squares.append(Z0)
        else:Z0['binary_discriminant']=str(d0)
     res.append(Z0)
  edges=Counter(tuple(tuple(tuple(a)for a in x)for x in z['factors'])for z in squares)
  vertices=Counter(v for E in edges for v in E)
  print('edges',len(edges),'vertices',len(vertices),'largest supports',[k for v,k in vertices.most_common(10)],flush=True)
  for e,s in edges.most_common(8):print('edge',s,[list(f)[:12]for f in e],flush=True)
  out=dict(source=J['source'],records=res,split_quadrics=squares,edges=[dict(factors=e,occurrences=s)for e,s in edges.items()],rank_histogram=ct,seconds=time.perf_counter()-t0,scope='Quadratic coefficient forms on full Zariski tangent, for rows whose entire Jacobian vanishes structurally. Split 2×2 quadratic factors give a union-of-linear-flags necessary condition on tangents of exact arcs, not a rank or reduced-smoothness claim.')
  (p/f'F239-C411-STRUCTURAL-BINARY-TANGENT-QUADRICS-cap{cap}.json').write_text(json.dumps(out,indent=2)+chr(10));print(ct,'square count',len(squares),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3])if len(sys.argv)>3 else 0)
