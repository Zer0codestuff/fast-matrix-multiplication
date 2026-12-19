"""Complete rational gauges for the singleton subprofile of a grouped outer."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict, Counter
from flint import fmpq_mat,fmpq
import json,time,sys
from F120_exact_singleton_kill_cover import mat,R,pair,matrix
from F40_cross_group_rank_substitution import cols,rows,null,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent
def spaces(T,d,c):
 V=[R(fmpq_mat(0,d),M) for M in T];U=[M for M in sorted(set(V)) if 0<len(M)<=c];M=[mat(v,d)for v in U];L=[()];S={()};
 for u in L:
   H=mat(u,d)
   for v in M:
     w=R(H,v)
     if len(w)<=c and w not in S:L.append(w);S.add(w)
 N=[null(mat(u,d))for u in L];G=[sum((1<<j) for j,B in enumerate(T) if not any((B*u).entries()))for u in N]
 return L,N,G
def run(h,rr):
 J=json.loads((p/'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n12.json').read_text());Z=J['survivors'][33 if h==0 else 34]['translated'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};q0=q[-h:]+q[:-h]if h else q;T0=[tuple(C(V.tolist())for V in W)for W in outer_read(q0,DB[file])];assert check_q(q0,T0);A=[W[h:]+W[:h]for W in T0];S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];d=q[2];t=time.perf_counter();res=[]
 for r in rr:
   L,X,LB=spaces([A[k][1]for k in T],d,d-r)
   R0,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
   print('spans',h,r,len(L),len(R0),flush=True);B=defaultdict(list);nh=0
   for i,x in enumerate(X):
      for j,z in enumerate(Y):
         if (z.transpose()*x).rank()<r:continue
         m=LB[i]|RB[j];nh+=1;B[m].append((i,j))
   print('exact masks',h,r,len(B),nh,'top active',len(idx)-max(t.bit_count()for t in B),flush=True);F=[];lead=max(t.bit_count()for t in B);Q={}
   for m in sorted(B,key=lambda s:(-s.bit_count(),s)):
      if any(m|v==v for v in F):continue
      F.append(m)
   for m,V in B.items():
      # exact labeled maximal singleton atlas; explore all ambient pairs with up to 3 extra active singleton terms
      if m not in F and m.bit_count()<lead-3:continue
      for i,j in V:
         U,V0=pair(X[i],Y[j],r);Z0=null(V0);H=fmpq_mat([a+b for a,b in zip(U.tolist(),Z0.tolist(),strict=True)])
         assert cols(H,list(range(r)))==U and rows(H.inv(),list(range(r)))==V0
         M=matrix(A,U,V0,G0,S);w=tuple(z.rank()for z in M);a=sum((1<<k)for k,l in enumerate(idx)if w[l]==0);assert a|m==a
         if w not in Q:Q[w]=dict(ranks=w,singleton_mask=a,ambient_mask=m,ambient_dims=[X[i].ncols(),Y[j].ncols()],G=sha(H))
   print('collected exact rank vectors',h,r,len(Q),flush=True)
   res.append(dict(r=r,total_singleton=len(idx),left=len(L),right=len(R0),feasible_pairs=nh,all_mask_count=len(B),strongest_singleton_kills=lead,maximal_singleton_masks=F,all_masks=[dict(mask=m,ambient_pairs=len(v),fully_determined_pairs=sum(X[i].ncols()==r and Y[j].ncols()==r for i,j in v))for m,v in B.items()],certified_rank_vectors=list(Q.values())))
   (p/f'F123-R45-EXACT-SINGLETON-ATLAS-orientation{h}.json').write_text(json.dumps(dict(shape=q,orientation=h,singleton_group_ids=idx,group_sizes=list(map(len,G0)),scope='Complete all GL_d(Q) singleton kill masks up to downward closure (choose either B X=0 or Y C=0, enumerate all feasible span pairs; realization may include more kills). For complete tensor group-rank profiles only the shown exact samples, unless all groups are singleton. Never a global rank lower.',source=file,cases=res,seconds=time.perf_counter()-t),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
