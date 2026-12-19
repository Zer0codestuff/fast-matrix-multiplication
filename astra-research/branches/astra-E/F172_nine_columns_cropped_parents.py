"""Exact paired-space crop scouts for 3×3×9 from public rectangular parents."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
import json,time,sys
from flint import fmpq_mat,fmpq
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import pair
from F135_materialize_r45_fixture_leaves import stock,db
from F40_cross_group_rank_substitution import cols,rows,sha,rankfactor,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
p=Path(__file__).parent

def rot(Q,T,target):
 for i in range(3):
   q=Q[i:]+Q[:i]
   if q==target:return [V[i:]+V[:i]for V in T]
 for i in range(3):
   q=Q[i:]+Q[:i];q=(q[1],q[0],q[2])
   if q==target:return [(V[i].transpose(),V[(i+2)%3].transpose(),V[(i+1)%3].transpose())for V in T]
 raise ValueError((Q,target))
def comp(T,d):
 R=[]
 for k in range(3):
   G=defaultdict(list)
   for i,V in enumerate(T):
      s=next(x for x in V[k].entries()if x);G[tuple(x/s for x in V[k].entries())].append((i,s))
   D=[];r=0
   for g in G.values():
      a,b=(k+1)%3,(k+2)%3;U=fmpq_mat(T[g[0][0]][a].nrows()*T[g[0][0]][a].ncols(),T[g[0][0]][b].nrows()*T[g[0][0]][b].ncols())
      for j,c in g:U+=fmpq_mat([[c*x*y for y in T[j][b].entries()]for x in T[j][a].entries()])
      h=U.rank();r+=h;D.append((tuple(j for j,c in g),h))
   R.append((r,k,D))
 return min(R,key=lambda s:s[0])
def run(cap):
 records=[];t=time.perf_counter();best=63
 from F86_compile_five_stock_sources import exported
 from five_cut_transport import ROOT
 from fractions import Fraction as Fr
 seen=set();root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
 for f0 in (z for j in range(10,cap+1)for z in sorted(root.glob(f'*/3x3x{j}_m*.json'))):
   try:q,V=exported(f0)
   except (ValueError,TypeError,KeyError,AssertionError):continue
   f=tuple(sorted(q));p0=f[-1]
   if f[:2]!=(3,3) or not 10<=p0<=cap or len(V)>83:continue
   sig=tuple((str(w),tuple(tuple(z)for z in U))for w,U in V)
   if sig in seen:continue
   seen.add(sig);R=[]
   for w,U in V:
      F0=[fmpq_mat(q[j],q[(j+1)%3])for j in range(3)]
      for j,Z in enumerate(U):
         for a,b in Z:F0[j][a//F0[j].ncols(),a%F0[j].ncols()]=fmpq(str(w*b if j==0 else b))
      R.append(tuple(F0))
   T=rot(q,R,(3,3,p0));assert check_q((3,3,p0),T);t0=time.perf_counter();id=str(f0.relative_to(root));S=dict(rank=len(T))
   L,X,LB=spaces([A[1]for A in T],p0,p0-9);J,Y,RB=spaces([A[2].transpose()for A in T],p0,p0-9)
   pairs=0;zmax=0;Z=[]
   for i,x in enumerate(X):
    for j,y in enumerate(Y):
      if (y.transpose()*x).rank()<9:continue
      pairs+=1;mask=LB[i]|RB[j];zmax=max(zmax,mask.bit_count());Z.append((mask,i,j))
   Z.sort(reverse=True,key=lambda v:v[0].bit_count())
   print('spans',id,p0,len(T),len(L),len(J),pairs,'max singleton kills',zmax,flush=True)
   C0=Counter();att=None
   for m,i,j in Z:
      if m.bit_count()<zmax-3:break
      Q=pair(X[i],Y[j],9);assert Q is not None
      b,c=Q;A=[(O[0],O[1]*b,c*O[2])for O in T];A=[U for U in A if all(any(M.entries())for M in U)];C0['tested']+=1
      Rank,axis,groups=comp(A,9);C0[f'{len(A)}->{Rank}']+=1
      if att is None or Rank<att['rank']:
        assert check_q((3,3,9),A);X0=null(c);F=fmpq_mat([x+y for x,y in zip(b.tolist(),X0.tolist(),strict=True)])
        att=dict(rank=Rank,active_before=len(A),source=id,gauge=sha(F),group_axis=axis,groups=groups,ambient_indices=[i,j])
        if Rank<best:best=Rank;print('improved',best,id,'seconds',time.perf_counter()-t0,flush=True)
   records.append(dict(source=id,shape=f,rank=S['rank'],left_span=len(L),right_span=len(J),all_feasible_pairs=pairs,max_pure_zeros_complete=zmax,exact_scopes=C0,best=att,seconds=time.perf_counter()-t0))
   (p/f'F172-3x3x9-PAIRED-CROP-PARENTS-cap{cap}.json').write_text(json.dumps(dict(records=records,best=best,scope='Complete all GL_Q for maximum count of zero terms of each stock parent under paired standalone projection on long axis. Exact rank grouping replay at one witness per ambient pair within three pure-zero counts of maximum; not complete over nonlinear group rank moves or all tensors.'),indent=2)+chr(10));print('done',id,att['rank'],C0,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
