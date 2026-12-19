from F40_cross_group_rank_substitution import cols,rankfactor,null,try_column,eligible_rays,sha,replay
from itertools import product
def incidence_dirs(W,k):
 if k<3:return eligible_rays(W,k)
 from F120_exact_singleton_kill_cover import R,mat
 from F40_cross_group_rank_substitution import cols,null
 W0=[R(mat((),k),z)for z in W];V=[mat(z,k)for z in sorted(set(W0))if 0<len(z)<k];U=[()];seen={()};K={}
 for z in U:
    A=mat(z,k)
    for v in V:
       u=R(A,v)
       if len(u)<k and u not in seen:seen.add(u);U.append(u)
 for z in U:
    A=null(mat(z,k))
    for j in range(A.ncols()):
       v=cols(A,[j]);x=next(k for k in v.entries()if k);v=v/x;w=tuple(v.entries());m=sum(1<<j for j,T in enumerate(W)if not any((T*v).entries()));K[w]=(v,m)
 return list(K.values())

def price_search(M,U,Pr,Fits,addone=False):
 r=len(M);P=[rankfactor(m)for m in M];k=[L.ncols()for L,R in P];annL=[null(L.transpose()).transpose()for L,R in P];annR=[null(R).transpose()for L,R in P];count=0
 best=None;base=0
 for pivot,(L,R) in enumerate(P):
   q=L.ncols();
   if not q:continue
   a=incidence_dirs([W*L for W in (*annL,*Fits[0])],q);b=incidence_dirs([W*R.transpose()for W in (*annR,*Fits[1])],q)
   target=cols(U,[pivot]);cache={}
   for (x,a0),(y,b0)in product(a,b):
      z=(y.transpose()*x)[0,0]
      if not z:continue
      fit=(a0>>r)&(b0>>r);m=(a0|b0)&fit&~(1<<pivot);K=[j for j in range(r)if m>>j&1]
      if m not in cache:cache[m]=try_column(cols(U,K),target)if K else None
      v=cache[m]
      use=[]
      if v:use.append([(K[j],c)for j,c in v]);
      if addone:
        for extra in range(r):
          if extra==pivot or not(fit>>extra&1) or (m>>extra&1)or k[extra]>=2:continue
          if Pr[extra][k[extra]+1]-Pr[extra][k[extra]]>Pr[pivot][q]-Pr[pivot][q-1]:continue
          h=m|(1<<extra)
          H=sorted([*K,extra])
          if h not in cache:cache[h]=try_column(cols(U,H),target)
          v=cache[h]
          if v:use.append([(H[j],c)for j,c in v]);
      if not use:continue
      T=(L*x)*(y.transpose()*R)/z;J=M[pivot]-T;assert J.rank()==q-1
      for coeff in use:
        count+=1;res=[(g,M[g]+c*T)for g,c in coeff];
        vv=J.rank();r0=sum(Pr[g][V.rank()]-Pr[g][k[g]]for g,V in res)+Pr[pivot][vv]-Pr[pivot][q]
        if r0<base:
          base=r0;best=dict(pivot=pivot,negative=str(-1),receivers=[(i,str(c))for i,c in coeff],left=sha(L*x),right=sha(y.transpose()*R/z),saving=-r0,ranks=[(g,k[g],V.rank())for g,V in res]+[(pivot,k[pivot],vv)]),res+[(pivot,J)]
 return best,count

from pathlib import Path
import json,time,sys
from flint import fmpq_mat,fmpq
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F98_exceptional_receiver_cancel import search as exceptional,circuits
from F40_cross_group_rank_substitution import rows
p=Path(__file__).parent
def run():
  F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X=F[0]['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
  P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])]);Rel=circuits(UA,int(sys.argv[1]));print('circuits',len(Rel),flush=True)
  for Z in F:
    X=Z['source']
    if tuple(X['shape'])!=Q:continue
    a,b,c,h=Z['params'];cut=X['cut'];r=len(cut);H0=X['move'];P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r+1)]for m in sz]
    M=[];dim=(Q[1]*r,Q[0]*r)
    for g in G:
      U=fmpq_mat(*dim)
      for t in g:
        f=cols(T[t][1],cut).entries();z=rows(T[t][2],cut).entries();U+=fmpq_mat([[W[t]*x*y for y in z]for x in f]);
      M.append(U)
    M0=M[:];K=C(H0['raw']);M[H0['pivot']]-=K
    for j,w in H0['relation']:M[j]+=fmpq(str(w))*K
    assert [U.rank()for U in M]==H0['after'];replay(UA,M0,M)
    Fits=tuple([fmpq_mat(0,d)for _ in range(n)]for d in dim);stats=[];rec=[]
    for i in range(10):
      old=sum(P0[j][U.rank()]for j,U in enumerate(M))
      R,K=price_search(M,UA,P0,Fits,True)
      S,Ct=exceptional(M,UA,P0,Fits,Rel);stats.append(dict(simple=K,exceptional=Ct))
      if R is None and S is None:break
      if S and (R is None or old-S['rank']>R[0]['saving']):
         T=C(S['raw']);M[S['pivot']]-=T
         for j,w in S['relation']:M[j]+=fmpq(w)*T
         rec.append(dict(kind='exceptional',**S))
      else:
         R,U=R
         for j,t in U:M[j]=t
         rec.append(dict(kind='monotone with one priced recipient',**R))
      replay(UA,M0,M)
    best=sum(P0[j][A.rank()]for j,A in enumerate(M))
    item=dict(shape=Z['actual_shape'],before=Z['rank'],after=best,ranks=[A.rank()for A in M],moves=rec,counts=stats,cut=cut,params=Z['params']);D.append(item);print(item,flush=True)
  (p/f'F141-R45-POST-NONGAUGE-TRANSFER-SEARCH-k{sys.argv[1]}.json').write_text(json.dumps(dict(source=File,seconds=time.perf_counter()-t0,circuits=len(Rel),results=D,scope='same group frames and original low layer; further exact rank-one shifts after F136 style designated-receiver cancellation. Weighted pivot-only scout admits one recipient gaining (including triple2→3 at zero price); designated receiver scan follows all short circuits but values only one exact paired witness per branch. No global optimum.'),indent=2)+'\n')
if __name__=='__main__':run()
