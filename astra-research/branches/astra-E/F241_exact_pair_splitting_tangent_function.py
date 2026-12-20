"""Identify the single projective A-pair splitting direction in the full c411 tangent."""
from pathlib import Path
from collections import defaultdict,Counter
import json,time,sys
from flint import fmpq,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F40_cross_group_rank_substitution import cols,rows,ys
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(lift):
   J=json.loads(Path(lift).read_text());q,S=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,S)
   d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=len(J['tangent']);U=fmpq_mat(n*n0,N)
   for j,V in enumerate(J['tangent']):
      for i,w in V:U[i,j]=w
   K=defaultdict(list)
   for i,L in enumerate(T):
      A=L[0].entries();s=next(w for w in A if w);K[tuple(w/s for w in A)].append((i,s))
   R=[];D=[]
   for a,K0 in K.items():
      if len(K0)<2:continue
      (i,s),(j,t)=K0;b=next(i for i,w in enumerate(a)if w)
      Q=rows(U,list(range(i*n0,i*n0+d[0])))/s-rows(U,list(range(j*n0,j*n0+d[0])))/t
      W=Q.tolist()
      Z=fmpq_mat([[x-u*y for x,y in zip(w,W[b],strict=True)]for w,u in zip(W,a,strict=True)])
      rr=Z.rank();D.append(dict(pair=[i,j],individual_splitting_map_rank=rr));R.extend(Z.tolist())
   M=fmpq_mat(R);assert M.rank()==1
   t=next(A for A in M.tolist()if any(A));p0=next(x for x in t if x);a=[(i,str(w/p0))for i,w in enumerate(t)if w];assert a==[(263,'1'),(265,'-1')]
   out=dict(source=J['source'],full_tangent_dimension=N,combined_projective_first_factor_pair_splitting_rank=1,linear_function=a,number_of_nonzero_pair_splitting_maps=sum(x['individual_splitting_map_rank']!=0 for x in D),pair_maps=D,normalised_fixed_weight_tangent_dimension=N-1-sum(len(g)-1 for g in K.values()),scope='Exact Q tangent computation only. The hyperplane from the structural second-order necessary cone is precisely the directions preserving all originally proportional A pairs to first order. This does not certify local dimension 286.')
   (p/'F241-C411-EXACT-PAIR-SPLITTING-TANGENT-FUNCTION.json').write_text(json.dumps(out,indent=2)+chr(10));print({k:v if k!='pair_maps'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1])
