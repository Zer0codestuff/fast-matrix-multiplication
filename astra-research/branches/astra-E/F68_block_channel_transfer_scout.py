"""Exact rank-two simultaneous transfers over catalog common-A palettes and literal high cutoffs."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,sys,time
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,try_column,replay,sha,ys
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def stack0(L,c):return fmpq_mat([x for Z in L for x in Z.tolist()])if L else fmpq_mat(0,c)
def avail(M,q):
 return [(X,Y)for X,Y in [rankfactor(m)for m in M]]

def find(M,U,relations):
 J=avail(M,0);dims=[L.ncols()for L,R in J];AL=[null(A.transpose()).transpose()for A,B in J];AR=[null(B).transpose()for A,B in J];N=0
 for h,K,c in relations:
   bb=dims[h];
   if bb<2 or min(dims[i]for i in K)<2:continue
   L,R=J[h]; 
   for asg in product((0,1),repeat=len(K)):
      U0=null(stack0([AL[g]*L for g,x in zip(K,asg,strict=True)if x==0],bb));V0=null(stack0([AR[g]*R.transpose()for g,x in zip(K,asg,strict=True)if x==1],bb));
      if min(U0.ncols(),V0.ncols())<2:continue
      A=V0.transpose()*U0;N+=1
      j=ys(A)[:2]
      if len(j)<2:continue
      B=cols(A,j);i=ys(B.transpose());assert len(i)==2
      X=cols(U0,j);Y=cols(V0,i);W=Y.transpose()*X;assert W.det();T=(L*X)*(W.inv()*Y.transpose()*R);assert T.rank()==2
      M1=M.copy();M1[h]-=T
      for g,q0 in zip(K,c,strict=True):M1[g]+=q0*T
      assert M1[h].rank()==bb-2 and all(w.rank()<=d for w,d in zip(M1,dims,strict=True));replay(U,M,M1)
      return dict(pivot=h,receivers=K,relation=list(map(str,c)),sides=asg,before=dims,after=[r.rank()for r in M1],transfer=sha(T)),N
 return None,N

def check_q(q,T):
 A=defaultdict(F)
 for X in T:
  U=[[(i//q[(j+1)%3],i%q[(j+1)%3],F(str(x)))for i,x in enumerate(z.entries())if x]for j,z in enumerate(X)]
  for ((a,b,x),(i,j,y),(l,n,z))in product(*U):A[a,b,i,j,l,n]+=x*y*z
 return {k:x for k,x in A.items()if x}=={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,q))}

def run(nc):
 t0=time.time();L=json.loads((p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text())['sources'];cand=[z for z in L if any(len(j)>=3 for a,j in z['groups'])];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};print('candidates',len(cand),flush=True);wins=[];cnt=0;cells=0
 for S in cand[:nc]:
   q=tuple(S['shape']);A=[tuple(C(X.tolist())for X in V)for V in outer_read(q,DB[S['file']])];
   if not check_q(q,A):continue
   for j in range(3):
     q0=q[j:]+q[:j];X=[V[j:]+V[:j]for V in A];G=defaultdict(list);W=[]
     for i,(V,_,__)in enumerate(X):
        h=next(x for x in V.entries()if x);G[tuple((V/h).entries())].append(i);W.append(h);
     Q=list(G.values());good=[a for a in range(len(Q))if len(Q[a])>=2];
     if len(good)<3:continue
     U=fmpq_mat([[k[i]for k in G]for i in range(q0[0]*q0[1])]);rels=[]
     for a,b,h in combinations(good,3):
        I=(a,b,h);Y=null(cols(U,I));
        if Y.ncols()!=1 or not all(Y.entries()):continue
        c=Y.entries()
        for k,g in enumerate(I):rels.append((g,[h for h in I if h!=g],[-c[i]/c[k]for i in range(3)if i!=k]));
     if not rels:continue
     for r in range(2,q0[2]+1):
        for K in combinations(range(q0[2]),r):
           M=[]
           for g in Q:
              T=fmpq_mat(q0[1]*r,r*q0[0]);
              for i in g:
                 B=cols(X[i][1],list(K)).entries();C0=rows(X[i][2],list(K)).entries();T+=fmpq_mat([[W[i]*x*y for y in C0]for x in B]);
              M.append(T)
           f,k=find(M,U,rels);cells+=k;cnt+=1
           if f is not None:
             Y=dict(outer_file=S['file'],shape=q0,first_leg=j,cut=K,groups=Q,move=f);wins.append(Y);print('positive',S['file'],q0,K,sum(f['before']),sum(f['after']),flush=True)
   if cnt%50==0:print('at',S['file'],cnt,len(wins),time.time()-t0,flush=True)
 out=dict(source_candidates=len(cand),count=nc,fixtures=cnt,pairing_tests=cells,wins=wins,scope='same raw catalog palette, literal high cuts, 3-A-dependence moves, arbitrary rational paired rank-two subspaces on those tested receiver assignments',seconds=time.time()-t0);(p/f'F68-BLOCK-CHANNEL-TRANSFER-SCOUT-n{nc}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='wins'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
