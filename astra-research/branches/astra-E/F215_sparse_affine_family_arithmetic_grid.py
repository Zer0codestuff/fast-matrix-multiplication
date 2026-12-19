"""Rebase exact disjoint affine group motions into the original low-addition split and optimize parameters."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,ys
from F196_groupwise_row_column_exact_lines import terms_chart,exact_columns
from F212_affine_line_family_projective_events import factor_affine
from F206_rational_pencil_arithmetic_optimizer import compute,cse
from F217_global_isotropy_arithmetic_descent import shear
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from compose_E20_exact_rectangular import pack
from five_cut_transport import ROOT

def run(lift,fam,cap,gauges=()):
  J=json.loads(Path(lift).read_text());q=tuple(J['shape']);A,B,C=[q[z]*q[(z+1)%3]for z in range(3)]
  f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V0=exported(f);T=unpack(q,V0);n0=A+B+C;n=len(T)
  K=fmpq_mat(n*n0,len(J['tangent']))
  for j,A0 in enumerate(J['tangent']):
     for i,w in A0:K[i,j]=w
  G,N,U,M,V,r0=terms_chart(T,q,K);rr,cc=M[0].nrows(),M[0].ncols()
  F=json.loads(Path(fam).read_text());D=[z for A0 in F['records']for z in A0['exact_lines']];I=[{i for i in z['changed']}for z in D]
  select=[]
  for i,s in enumerate(I):
     if all(s.isdisjoint(I[j])for j in select):select.append(i)
  P=defaultdict(list);T0=[(X.entries(),Y.entries(),Z.entries())for X,Y,Z in T];OO=T0[:]
  for i,g in enumerate(G):
     t=next((k for k,j in enumerate(select)if i in I[j]),None)
     if t is None:continue
     Y=exact_columns(V[i]*fmpq_mat(D[select[t]]['direction']),rr,cc)[0];W=factor_affine(M[i],Y);r=len(g);assert len(W)==r
     B0=fmpq_mat([x[0]for x in W]).transpose();B1=fmpq_mat([x[1]for x in W]).transpose();C0=fmpq_mat([x[2]for x in W]);C1=fmpq_mat([x[3]for x in W]);H=fmpq_mat([T0[a][1]for a in g]).transpose()
     inds=ys(B0.transpose());L=rows(B0,inds).inv()*rows(H,inds);assert B0*L==H and L.det()
     B0=B0*L;B1=B1*L;C0=L.inv()*C0;C1=L.inv()*C1
     for k,j in enumerate(g):
        s=next(x for x in T0[j][0]if x)
        a,b,c=T0[j];d=cols(B1,[k]).entries();e=(rows(C1,[k])/s).entries()
        assert b==cols(B0,[k]).entries() and c==(rows(C0,[k])/s).entries()
        P[t].append((j,d,e))
  vals=[]
  for t in range(len(P)):
     S={fmpq(x)for x in (-3,-2,-1,0,1,2,3)}
     for g,B1,C1 in P[t]:
        for old,new in zip(T0[g][1:],[B1,C1],strict=True):
           for x,y in zip(old,new,strict=True):
              if y:
                 for a in (-1,0,1):S.add((a-x)/y)
     vals.append(sorted(S))
  print('disjoint chart',len(P),'slots',[len(P[i])for i in range(len(P))],'parameter sizes',list(map(len,vals)),flush=True)
  def candidate(z):
     F=T0[:]
     for u,t in enumerate(z):
        if not t:continue
        for g,B1,C1 in P[u]:
           a,b,c=T0[g]
           F[g]=a,[x+t*y for x,y in zip(b,B1,strict=True)],[x+t*y for x,y in zip(c,C1,strict=True)]
     for g in gauges:F=shear(F,q,*g)
     return F
  def cost(F):return compute(*zip(*F,strict=True))
  def emit(F,path):
     X=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in S)) for S in F]
     Q,Z=pack(q,X);assert check_q(Q,unpack(Q,Z))
     return put(p/path,Q,len(Z),iter(Z))
  old,ad,ows=cost(candidate([0]*len(vals)));tag="-gauged"if gauges else "";print('baseline',old,ad,ows,flush=True)
  import itertools,random
  G0=list(itertools.product(*vals))
  if len(G0)>cap:
      R=random.Random(550711);R.shuffle(G0);G0=G0[:cap]
  best=old;out=[];t0=time.perf_counter()
  for t in G0:
     F=candidate(t);v,na,ns=cost(F)
     if (sum(v),v)>=(sum(best),best):continue
     best=v;name=f'3x3x9_m63_Q_F215-affine-arith-{v[0]}-{v[1]}{tag}.txt.gz';z=dict(params=list(map(str,t)),operations=v,naive=na,scales=ns,archive=name,raw_sha=emit(F,name));out.append(z);print(z,flush=True)
  (p/('F215-C411-THREE-PARAMETER-AFFINE-ARITHMETIC-GAUGED.json'if gauges else 'F215-C411-THREE-PARAMETER-AFFINE-ARITHMETIC.json')).write_text(json.dumps(dict(records=out,baseline=old,best=best,grid=len(G0),per_dim=list(map(len,vals)),source=J['source'],seconds=time.perf_counter()-t0,scope='Exact independent disjoint mixed rank-two group lines rebased at t=0 to the untouched source split. Finite grid including every single coefficient zero/unit event, with same signed CSE budget on the base.'),indent=2)+chr(10));print('final',len(G0),old,best,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3])if len(sys.argv)>3 else 4000,[tuple(map(int,v.split(",")))for v in sys.argv[4:]])
