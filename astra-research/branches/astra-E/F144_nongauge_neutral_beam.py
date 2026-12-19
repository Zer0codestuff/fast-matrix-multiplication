"""Look beyond greedy cross-group elementary paths, including neutral and bounded-price uphill states."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
import json,time,sys
from flint import fmpq_mat,fmpq
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F98_exceptional_receiver_cancel import circuits
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay
from F141_post_nongauge_transfer_search import incidence_dirs
p=Path(__file__).parent
def gen(M,U,Pr,Rel,bar):
 P=[rankfactor(m)for m in M];k=[L.ncols()for L,R in P];AN=[null(L.transpose()).transpose()for L,R in P];AM=[null(R).transpose()for L,R in P];old=sum(Pr[g][v]for g,v in enumerate(k));seen=set();count=0
 for pivot,(L,R) in enumerate(P):
   r=L.ncols()
   if not r:continue
   if len(Rel[pivot])==0:continue
   E0={};A=incidence_dirs([W*L for W in AN],r);B=incidence_dirs([W*R.transpose()for W in AM],r);
   for (x,a),(y,b) in product(A,B):
       v=(y.transpose()*x)[0,0]
       if not v:continue
       T=(L*x)*(y.transpose()*R/v);key=sha(T)
       if key in E0:continue
       E0[key]=(T,a|b)
   for T,mask in E0.values():
      if any(max(abs(int(x.numerator)),int(x.denominator))>49 for x in T.entries()):continue
      J=M[pivot]-T;assert J.rank()==r-1
      for rel,rm in Rel[pivot]:
         # Allow at most one recipient outside one-sided containments, even when counts go uphill.
         if (rm&~mask).bit_count()>1:continue
         count+=1;res=[];cost=old+Pr[pivot][r-1]-Pr[pivot][r]
         for g,c in rel:
            Z=M[g]+c*T;d=Z.rank();cost+=Pr[g][d]-Pr[g][k[g]];res.append((g,Z,d))
         if cost>bar:continue
         K=M.copy();K[pivot]=J;
         for g,Z,d in res:K[g]=Z
         key=tuple(sha(v)for v in K)
         if key in seen:continue
         seen.add(key)
         x=dict(pivot=pivot,negative=-1,receivers=[(g,str(c))for g,c in rel],raw=sha(T),score=cost,old=old,ranks=[(pivot,r,r-1),*[(g,k[g],d)for g,_,d in res]])
         yield K,key,cost,x

def run(width,depth,start):
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X=F[start]['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])]);Rel=defaultdict(list)
 for i,A in circuits(UA,4):Rel[i].append((A,sum(1<<j for j,c in A)))
 Z=F[start];a,b,c,h=Z['params'];cut=X['cut'];r=len(cut);H0=X['move'];P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r+1)]for m in sz]
 M=[];dim=(Q[1]*r,Q[0]*r)
 for g in G:
   U=fmpq_mat(*dim)
   for t in g:
      u=cols(T[t][1],cut).entries();v=rows(T[t][2],cut).entries();U+=fmpq_mat([[W[t]*x*y for y in v]for x in u])
   M.append(U)
 orig=M[:];K=C(H0['raw']);M[H0['pivot']]-=K
 for j,w in H0['relation']:M[j]+=fmpq(str(w))*K
 M1=M[:]
 V=json.loads((p/'F141-R45-POST-NONGAUGE-TRANSFER-SEARCH-k4.json').read_text())['results'];V=next(z for z in V if z['shape']==Z['actual_shape'])
 for A in V['moves']:
   K=C(A['left'])*C(A['right']) if 'left' in A else C(A['raw']);M1[A['pivot']]-=K
   for j,w in A.get('receivers',A.get('relation')):M1[j]+=fmpq(str(w))*K
 replay(UA,orig,M1);best=V['after'];seen=set();scr=sum(P0[i][x.rank()]for i,x in enumerate(M1));assert scr==best
 J=[(best,M1,[]),(Z['rank'],M,['from original one transfer'])];B=J[0];cap=160;boards=[]
 for it in range(depth):
    D0=[];Q0=Counter()
    for b0,M,trail in J:
      for A,key,c0,rec in gen(M,UA,P0,Rel,best+cap):
         if key in seen:continue
         seen.add(key);Q0[c0]+=1
         R=(c0,A,[*trail,rec]);D0.append(R)
         if c0<best:
            B=R;best=c0;replay(UA,orig,A);print('improved',best,'depth',it+1,'moves',B[-1],flush=True)
    if not D0:break
    D0.sort(key=lambda t:(t[0],sum(A.rank()for A in t[1]),tuple(A.rank()for A in t[1])));J=D0[:width]
    boards.append(dict(depth=it+1,visited=len(seen),bands=sorted(Q0.items()),kept=len(J)));print(boards[-1],flush=True)
 O=dict(source=File,shape=Z['actual_shape'],cut=cut,width=width,depth=depth,prior=V['after'],rank=best,ranks=[A.rank()for A in B[1]],moves=B[2],census=boards,seconds=time.perf_counter()-t0,scope='Finite beam of rank-one rational transitions on short exact circuits; explicit caps on coefficients, retained states and price debt, not complete. All successful motions replayed in the whole high tensor.')
 (p/f'F144-R45-NEUTRAL-BEAM-start{start}-w{width}-d{depth}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='moves'else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
