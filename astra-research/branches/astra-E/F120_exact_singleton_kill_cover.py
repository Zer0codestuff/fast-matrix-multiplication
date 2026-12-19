"""Full exact two-sided C-gauge witnesses for transferred profiles via singleton-kill flags."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict, Counter
from flint import fmpq_mat,fmpq
import json,sys,time
from F98_exceptional_receiver_cancel import E
from F40_cross_group_rank_substitution import cols,rows,null,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def mat(V,d):return fmpq_mat(V) if V else fmpq_mat(0,d)
def R(A,B):
 Q=fmpq_mat(A.tolist()+B.tolist()) if A.nrows() or B.nrows() else A
 H,r=Q.rref()
 return tuple(tuple(v for v in U) for U in H.tolist()[:r])
def matrix(AS,U,V,G,W):
 b=[(F[1]*U).entries()for F in AS];c=[(V*F[2]).entries()for F in AS]
 d0,d1=len(b[0]),len(c[0]);Q=[]
 for g in G:
   h=fmpq_mat(d0,d1)
   for t in g:h+=fmpq_mat([[W[t]*x*y for y in c[t]]for x in b[t]])
   Q.append(h)
 return Q
def pair(X,Z,r):
 H=Z.transpose()*X;_,k=H.rref()
 if k<r:return None
 jj=[];ii=[];K=X.ncols();L=Z.ncols()
 for j in range(K):
    if len(jj)==r:break
    if cols(H,jj+[j]).rank()>len(jj):jj.append(j)
 for i in range(L):
    if len(ii)==r:break
    if rows(cols(H,jj),ii+[i]).rank()>len(ii):ii.append(i)
 A=cols(X,jj);B=cols(Z,ii).transpose();B=(B*A).inv()*B
 return A,B

def exact_cover(A,G,W,cut,after,extend):
 d=A[0][1].ncols();r=len(cut);zero=[j for j,g in enumerate(G) if len(g)==1 and after[j]==0];K={((),())}
 constraints=[(A[G[j][0]][1],A[G[j][0]][2].transpose())for j in zero]
 for X,Y in constraints:
    U=set()
    for a,b in K:
       a0=R(mat(a,d),X);b0=R(mat(b,d),Y)
       if len(a0)<=d-r:U.add((a0,b))
       if len(b0)<=d-r:U.add((a,b0))
    K=U
 valid=defaultdict(list);nh=0
 def add(X,Z,target=True):
    nonlocal nh
    P=pair(X,Z,r)
    if P is None:return
    nh+=1
    U,V=P;M=matrix(A,U,V,G,W);q=tuple(B.rank()for B in M)
    if any(t>m for t,m in zip(q,after,strict=True)):return
    J=[i for i in range(d) if i not in cut];Z0=null(V);Z1=cols(fmpq_mat([a+b for a,b in zip(U.tolist(),Z0.tolist(),strict=True)]),[cut.index(i) if i in cut else r+J.index(i) for i in range(d)])
    assert cols(Z1,cut)==U and rows(Z1.inv(),cut)==V
    Zg=sha(Z1);l=valid[q]
    if len(l)<3 and Zg not in l:l.append(Zg)
 lex=sorted(K)
 for a,b in lex:
    X=null(mat(a,d));Z=null(mat(b,d));add(X,Z)
    if valid or not extend:continue
    M=matrix(A,X,Z.transpose(),G,W)
    failed=[g for g,v,m in zip(G,M,after,strict=True) if v.rank()>m and len(g)>1]
    # One low-dimensional pencil at a time; no claim to span all Q dependencies.
    for g in failed:
       for t in product((0,1,-1),repeat=len(g)):
          w=next((x for x in t if x),0)
          if w!=1:continue
          B=sum((s*A[i][1] for s,i in zip(t,g,strict=True)),fmpq_mat(A[0][1].nrows(),d))
          C0=sum((s*A[i][2].transpose() for s,i in zip(t,g,strict=True)),fmpq_mat(A[0][2].ncols(),d))
          for aa,bb in [(R(mat(a,d),B),b),(a,R(mat(b,d),C0))]:
             if len(aa)>d-r or len(bb)>d-r:continue
             add(null(mat(aa,d)),null(mat(bb,d)))
       if valid:break
 return dict(singleton_zero_targets=zero,admissible_ambient_pairs=len(K),constructed_pair_flags=nh,witnesses=[dict(ranks=q,gauges=l)for q,l in sorted(valid.items())])

def run():
 J=json.loads((p/'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n12.json').read_text());DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};D={};R0=[];tm=time.perf_counter()
 for i,Sd in enumerate(J['survivors']):
   Z=Sd['translated'];q=tuple(Z['shape']);file=Z['source'];h=Z.get('ordinary_orientation',Z.get('native_rotation'));cut=Z['cut'];G=Z.get('group_tags')or Z['groups'];M=Z['move']
   if (file,h)not in D:
     q0=q[-h:]+q[:-h]if h else q;T0=[tuple(C(V.tolist())for V in W)for W in outer_read(q0,DB[file])];assert check_q(q0,T0);A=[W[h:]+W[:h]for W in T0];S=[next(x for x in U[0].entries()if x)for U in A];D[file,h]=A,S
   A,S=D[file,h];res=exact_cover(A,G,S,cut,M['after'],True);R0.append(dict(fixture=i,orig=Sd['original_fixture'],method=Sd['method'],source=file,shape=q,cut=cut,**res))
   print(i,file,cut,res['singleton_zero_targets'],res['admissible_ambient_pairs'],res['constructed_pair_flags'],len(res['witnesses']),flush=True)
 O=dict(n=len(R0),covered=sum(bool(x['witnesses'])for x in R0),seconds=time.perf_counter()-tm,scope='complete choices of sides to kill every requested singleton; one pivot-pair flag per ambient choice and optional small pencil extension, componentwise true rank equality/dominance validated exactly for all groups; no claim of general two-sided necessity',fixtures=R0);(p/'F120-EXACT-SINGLETON-KILL-COVER-n44.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='fixtures' else len(v) for k,v in O.items()},flush=True)
if __name__=='__main__':run()
