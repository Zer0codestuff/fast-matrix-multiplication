"""Exact rank≤2 pivot; at least two designated receiver cancellations in F98 candidate charts."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from flint import fmpq_mat
import json,sys,time
from F98_exceptional_receiver_cancel import circuits,zero
from F105_binary_pivot_multi_receiver import solve
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,try_column,replay,sha,ys
from F68_block_channel_transfer_scout import stack0,check_q
from F33_p7_pencil_atlas import C
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def multi(M,U,rel):
 J=list(map(rankfactor,M));dims=[A.ncols()for A,B in J];AL=[null(A.transpose()).transpose()for A,B in J];AR=[null(B).transpose()for A,B in J];old=sum(dims);best=old;win=None;stats=Counter()
 for h,receivers in rel:
    r=dims[h]
    if not 0<r<=2:continue
    A,B=J[h];ids=[j for j,c in receivers];restr={j:(AL[j]*A,AR[j]*B.transpose())for j in ids};mats={}
    for i,c in receivers:
      if not dims[i]:continue
      L,R=J[i];xx=ys(L.transpose());yy=ys(R);X=rows(L,xx).inv()*rows(A,xx);Y=cols(B,yy)*cols(R,yy).inv();mats[i]=c*(Y*X)
    for k in range(2,len(mats)+1):
      for T in combinations(mats,k):
        others=[j for j in ids if j not in T];L=[restr[j][0]for j in T];R=[restr[j][1]for j in T];stats['designated sets']+=1
        X=null(stack0(L,r));Y=null(stack0(R,r))
        if not X.ncols()or not Y.ncols():continue
        for S in product((0,1,2),repeat=len(others)):
           q=null(stack0([*L,*(restr[j][0]for j,v in zip(others,S,strict=True)if v==0)],r));v=null(stack0([*R,*(restr[j][1]for j,w in zip(others,S,strict=True)if w==1)],r));stats['layouts']+=1
           if not q.ncols() or not v.ncols():continue
           Q=[v.transpose()*q,*[v.transpose()*mats[j]*q for j in T]];stats['finite systems']+=1;res=solve(Q,[1]+[-1]*k)
           if res is None:continue
           x,y=res;x=q*x;y=v*y;assert (y.transpose()*x)[0,0]==1;W=(A*x)*(y.transpose()*B);M0=M.copy();M0[h]-=W
           for j,c in receivers:M0[j]+=c*W
           H=[G.rank()for G in M0];assert H[h]+1==dims[h] and all(H[j]+1==dims[j]for j in T);cost=sum(H);stats['multiple verified']+=1
           if cost<best:
             best=cost;replay(U,M,M0);win=dict(pivot=h,old=old,rank=cost,before=dims,after=H,designated=T,receivers=[(j,str(c))for j,c in receivers],raw=sha(W));print('take',old,cost,h,T,flush=True)
 return win,stats

def run(nc):
 A=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};D={};tm=time.perf_counter();Q0=Counter();L=[]
 for W in A[:nc]:
   f=W['source'];h=W['ordinary_orientation'];q=tuple(W['shape']);K=W['cut'];r=len(K);q0=q[-h:]+q[:-h] if h else q
   if (f,h) not in D:
     Z=[tuple(C(X.tolist())for X in V)for V in outer_read(q0,DB[f])];assert check_q(q0,Z);X=[V[h:]+V[:h]for V in Z];G=defaultdict(list);S=[]
     for i,(V,_,__)in enumerate(X):
        t=next(z for z in V.entries()if z);G[tuple((V/t).entries())].append(i);S.append(t)
     G0=list(G.values());U=fmpq_mat([[k[i]for k in G]for i in range(q[0]*q[1])]);Rel=circuits(U,4);D[f,h]=X,G0,S,U,Rel
   X,G0,S,U,Rel=D[f,h];assert G0==W['group_tags'];M=[]
   for G in G0:
      C0=fmpq_mat(q[1]*r,r*q[0]);
      for a in G:
         row=cols(X[a][1],list(K)).entries();col=rows(X[a][2],list(K)).entries();C0+=fmpq_mat([[S[a]*x*y for y in col]for x in row]);
      M.append(C0)
   res,stats=multi(M,U,Rel);Q0+=stats
   if res:L.append(dict(source=f,shape=q,native_rotation=h,cut=K,groups=G0,move=res))
   print('scanned',f,q,K,bool(res),stats,time.perf_counter()-tm,flush=True)
 J=dict(scanned=min(nc,len(A)),stats=Q0,wins=L,scope='complete designated multiple-receiver rank drops for pivot of rank≤2 and A circuits arity≤4, finite tested source charts; unit high-channel cost only');(p/f'F105-PUBLIC-SIMULTANEOUS-RECEIVERS-n{nc}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
