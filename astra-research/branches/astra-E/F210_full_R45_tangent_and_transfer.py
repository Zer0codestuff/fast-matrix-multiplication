"""Direct complete tangent lift and whole-group transfers for the public 2x4x7/r45 outer."""
from pathlib import Path
from collections import defaultdict,Counter
import json,time,sys
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F40_cross_group_rank_substitution import cols,rows,try_column
from F193_nine_column_exact_tangent_lift import rational_lift
from F201_whole_pivot_pencil_transfers import solve
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p

def run(prime):
   J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];q=tuple(X['shape']);assert q==(2,4,7)and X['ordinary_orientation']==0
   name=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==name);T=[tuple(C(V.tolist())for V in W)for W in outer_read(q,S0)];assert check_q(q,T);tt=time.perf_counter()
   W=[next(x for x in A[0].entries()if x)for A in T];N=[A[0]/W[i]for i,A in enumerate(T)]
   G=X['group_tags'];UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(q[0]*q[1])])
   M=[]
   for g in G:
      V=fmpq_mat(q[1]*q[2],q[2]*q[0])
      for j in g:V+=fmpq_mat([[W[j]*x*y for y in T[j][2].entries()]for x in T[j][1].entries()])
      M.append(V)
   D,F=solve(M,UA,[list(range(min(A.nrows(),A.ncols())+1))for A in M],100000)
   P=dict(source=name,shape=q,whole_transfer=F,physical=None)
   if D:
      H,Z=shape_back(q,D[0],G,N);assert check_q(H,unpack(H,Z));a=f'2x4x7_m{len(Z)}_Q_F210-full-outer-whole-transfer.txt.gz';P['physical']=dict(rank=len(Z),archive=a,raw_sha=put(p/a,H,len(Z),iter(Z)),solve=D[1])
   print('whole transfer',P['physical'],{k:v for k,v in F.items()if k!='checked_pivots'},flush=True)
   (p/'F210-R45-FULL-OUTER-TANGENT-MATRIX.json').write_text(json.dumps(P,separators=(',',':'))+chr(10))
   H,cert=rational_lift(q,T,prime);d=[q[k]*q[(k+1)%3]for k in range(3)];s=sum(d);n=len(T);K=fmpq_mat(n*s,len(H))
   for j,U in enumerate(H):
      for i,w in U:K[i,j]=str(w)
   L=[]
   for g,V in enumerate(T):
      A=rows(K,list(range(g*s,(g+1)*s)));v=fmpq_mat([[-w]for w in V[0].entries()]+[[0]]*(d[1]+d[2]))
      u=try_column(A,v);L.append(dict(pivot=g,projection_rank=A.rank(),admits_infinitesimal_delete=u is not None,coefficients=[]if u is None else [(a,str(b))for a,b in u]))
   P.update(certificate=cert,tangent=[[(a,str(b))for a,b in v]for v in H],delete_scan=L,seconds=time.perf_counter()-tt)
   (p/'F210-R45-FULL-OUTER-TANGENT-MATRIX.json').write_text(json.dumps(P,separators=(',',':'))+chr(10))
   print('whole tangent',len(H),'deletable tangent pivots',sum(z['admits_infinitesimal_delete']for z in L),'seconds',P['seconds'],flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 65521)
