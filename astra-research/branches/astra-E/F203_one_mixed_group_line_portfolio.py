"""Finite line portfolio: one mixed rank-two group at a time, exact rational pencil replay."""
from itertools import product,combinations
from collections import Counter
import json,time,sys
from pathlib import Path
from flint import fmpq_mat,nmod_mat,fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,ys,replay
from F196_groupwise_row_column_exact_lines import terms_chart,exact_columns
from F197_rank_two_line_mixed_group_census import convert,null0
from F200_one_mixed_rank_two_line import check_mixed,gcd_pencil
from F201_whole_pivot_pencil_transfers import pencil
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def select(A,d,excluded,p,cap,max_cells):
  E=nmod_mat(d,d,[int(i==j)for i in range(d)for j in range(d)],p);seen=set();C=Counter();leaf=[]
  order=sorted(range(len(A)),key=lambda g:(-min(U.nrows()for U in A[g]),-max(U.nrows()for U in A[g]),g))
  def dfs(X,mask,sel):
     if C['nodes']>=cap or len(leaf)>=max_cells:return
     k=None;choice=[]
     for i in order:
        if not mask>>i&1:continue
        L=[];AB=A[i]
        for j,U in enumerate(AB):
           V=U*X
           if not any(V.entries()):
              L=[(X,j)];break
           W,s=null0(V,p)
           if W.ncols():L.append((X*W,j))
        k=i;choice=L;break
     if k is None:
        leaf.append((X,sel));return
     key=(mask,tuple(int(x)for x in X.transpose().rref()[0].entries()))
     if key in seen:return
     seen.add(key);C['nodes']+=1
     if not choice:C['zero']+=1;return
     for X1,s in choice:dfs(X1,mask^(1<<k),sel+[(k,s)])
  dfs(E,((1<<len(A))-1)^(1<<excluded),[])
  return leaf,C

def run(file,prime,max_cells,dest="F203-EXACT-ONE-MIXED-LINE-PORTFOLIO.json"):
   J=json.loads(Path(file).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V0=exported(f);T=unpack(q,V0)
   n0=sum(q[j]*q[(j+1)%3]for j in range(3));n=len(T);Z=fmpq_mat(n*n0,len(J['tangent']))
   for j,A in enumerate(J['tangent']):
     for i,w in A:Z[i,j]=w
   G,N,U,M,V,r0=terms_chart(T,q,Z);rr,cc=M[0].nrows(),M[0].ncols();d=V[0].ncols();print('groups',len(G),'chart',d,flush=True)
   dM=[exact_columns(A,rr,cc)for A in V]
   A=[];sz=list(map(len,G))
   for W,V0 in zip(M,dM,strict=True):
       L,R=rankfactor(W);P=null(L.transpose()).transpose();Q0=null(R)
       A.append((fmpq_mat([(P*A).entries()for A in V0]).transpose(),fmpq_mat([(A*Q0).entries()for A in V0]).transpose()))
   def rb(X):
      Q,r=convert(X,prime).rref()
      return nmod_mat(r,Q.ncols(),[Q[i,j]for i in range(r)for j in range(Q.ncols())],prime)
   B=[(rb(L),rb(R))for L,R in A]
   f=p/dest
   out=json.loads(f.read_text())['records']if f.exists()else[]
   directions=[fmpq_mat(x['direction'])for z in out for x in z['exact_lines']];t=time.perf_counter();seen={sha(X)for X in directions};done={a['group']for a in out}
   for g in range(len(G)):
      if sz[g]!=2 or g in done:continue
      L,C0=select(B,d,g,prime,12000,max_cells);ct=Counter();O=[];remember=[]
      for X0,sel in L:
         U1=fmpq_mat([x for k,h in sel for x in A[k][h].tolist()]);X=null(U1);ct['raw '+str(X.ncols())]+=1
         if not X.ncols():continue
         Vs=exact_columns(V[g]*X,rr,cc)
         cand=[]
         if X.ncols()==1:
            if check_mixed(M[g],Vs[0]):cand=[cols(X,[0])]
         else:
            for i,j in combinations(range(X.ncols()),2):
               F,tests=gcd_pencil(M[g],[Vs[i],Vs[j]])
               if not F:roots=[0,1,-1]
               else:roots=[w for w,s in F.roots()]
               for u in roots:
                  cand.append(cols(X,[i])+u*cols(X,[j]))
               if check_mixed(M[g],Vs[j]):cand.append(cols(X,[j]))
         for X0 in cand:
            v=next(x for x in X0.entries()if x);X0=X0/v;s=sha(X0)
            if s in seen:continue
            seen.add(s);directions.append(X0)
            H=[exact_columns(W*X0,rr,cc)[0]for W in V]
            assert all(check_mixed(Z,W)for Z,W in zip(M,H,strict=True))
            W=[pencil(m,d0)for m,d0 in zip(M,H,strict=True)];assert all(k==m.rank()for(k,_),m in zip(W,M,strict=True))
            exc=sorted({t for k,X in W for t in X});K0=dict(direction=s,affine_rank_exceptions=list(map(str,exc)),changed=[i for i,M0 in enumerate(H)if any(M0.entries())],ranks=[]);O.append(K0);ct['exact lines']+=1
            for z in exc:
               MM=[m+z*d0 for m,d0 in zip(M,H,strict=True)];replay(U,M,MM);rank=sum(A.rank()for A in MM);K0['ranks'].append([str(z),rank])
               if rank<63:
                  Q,V1=shape_back(q,MM,G,N);assert check_q(Q,unpack(Q,V1));dest=f'3x3x9_m{rank}_Q_F203-one-mixed-line.txt.gz';K0['file']=dest;K0['sha']=put(p/dest,Q,rank,iter(V1));print('physical rank gain',g,z,rank,flush=True)
      rr0=fmpq_mat([x.entries()for x in directions]).rank() if directions else 0
      a=dict(group=g,terms=G[g],finite_node_stats=C0,modular_domains=len(L),rational_domain_stats=ct,exact_lines=O,direction_span_dim=rr0);out.append(a)
      print({k:v if k!='exact_lines'else len(v)for k,v in a.items()},time.perf_counter()-t,flush=True)
      f.write_text(json.dumps(dict(records=out,chart_dim=d,source=J['source'],seconds=time.perf_counter()-t,scope='Finite modular ambient direction menu then exact rational fibres and rank-two line equations. Not a complete rational one-mixed census: modular memo can merge chart selectors and width2 slices sampled for larger dimension. Exact rank-drop parameters tested for each resulting line.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 32,sys.argv[4]if len(sys.argv)>4 else "F203-EXACT-ONE-MIXED-LINE-PORTFOLIO.json")
