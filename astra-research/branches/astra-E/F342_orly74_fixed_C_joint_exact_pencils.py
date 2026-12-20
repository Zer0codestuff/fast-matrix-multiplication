"""Combine independently exact Orly74 pencils and test joint singular/scaled infinity points."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from fractions import Fraction
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
def run(path,cap):
  t0=time.perf_counter();J=json.loads((p/path).read_text());q,T=get('2x6x8_m74_Q_F135-Orly.txt.gz');n=len(T);pr=65521
  A,B,C=[[U[j]for U in T]for j in range(3)];a,b,c=[len(U[0])for U in (A,B,C)]
  U=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);target=U*B0
  I=ys(U.transpose());Q=rows(U,I).inv();BM=nmod_mat(n,b,[rational_mod(w,pr)for w in B0.entries()],pr)
  ideals=[]
  for s in J['records']:
      V=[[fmpq(w)for w in U0]for U0 in s['linear_A']];U1=fmpq_mat([[V[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);M=Q*rows(U1,I);E=U1-U*M
      ideals.append((s['tag'],V,U1,M,E,nmod_mat(n,n,[rational_mod(w,pr)for w in M.entries()],pr)))
  F=[];seen=set()
  for i in range(len(ideals)):
      U0=[i]
      for j in list(range(i+1,len(ideals)))+list(range(i)):
         P=[*U0,j];Q0=fmpq_mat([[w for V in ideals[k][1]for w in V]for k in P])
         if Q0.rank()!=len(P):continue
         L=closure(B0,[ideals[k][3]for k in P],[ideals[k][4]for k in P])
         if L is not None:U0=P
      Q1=tuple(sorted(U0))
      if Q1 in seen:continue
      seen.add(Q1);F.append(Q1)
  F.sort(key=lambda t:(-len(t),t));print('joint exact charts',F,time.perf_counter()-t0,flush=True)
  stats=Counter();R=[];best=n;rng=Random(342);done=set()
  def full(L,param,inf=False):
     nonlocal best
     if inf:L=[u if any(u)else v for u,v in zip(L,A,strict=True)]
     q0=fmpq_mat([[L[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
     ib=ys(q0);P=cols(q0,ib);rr=ys(P.transpose());B1=rows(P,rr).inv()*rows(target,rr)
     stats['exact Q candidates']+=1
     if P*B1!=target:stats['inconsistent']+=1;return None
     W=[[L[g],V,C[g]]for g,V in zip(ib,B1.tolist(),strict=True)];Y,z=merge(W);r=len(Y);stats[f'physical {r}']+=1
     if r<best:
        file=f'2x6x8_m{r}_Q_F342-C-fixed-joint-pencils.txt.gz';h0=put_exact(q,Y,file);best=r;O=dict(rank=r,archive=file,raw_sha=h0,params=param,infinite=inf,raw_A=[[str(x)for x in V]for V in L]);R.append(O);print('FOUND',O,time.perf_counter()-t0,flush=True)
     return r
  def test(A0,M,param):
     k=tuple(w for v in A0 for w in v)
     if k in done:return
     done.add(k);stats['projective exact designs checked']+=1
     if not M.det():return full(A0,param)
     B1=M.inv()*BM
     R0=[list(map(int,W))for W in B1.tolist()];pM=[[rational_mod(w,pr)for w in V]for V in A0];H=set()
     for V,Q in zip(pM,R0,strict=True):
         x=next((v for v in V if v),None);y=next((v for v in Q if v),None)
         if x is None or y is None:return full(A0,param)
         h=(tuple(v*pow(x,-1,pr)%pr for v in V),tuple(v*pow(y,-1,pr)%pr for v in Q))
         if h in H:return full(A0,param)
         H.add(h)
     stats['modular certificate full rank and no proportional dyad']+=1
  for P in F:
     O=closure(B0,[ideals[k][3]for k in P],[ideals[k][4]for k in P]);assert O is not None
     D0=[ideals[i]for i in P];d=len(P)
     pure=list(product((-1,0,1),repeat=d))
     if len(pure)>cap:rng.shuffle(pure);pure=pure[:cap]
     opt=pure+[tuple(rng.choice((fmpq(-2),fmpq(-1),fmpq('-1/2'),fmpq(0),fmpq('1/2'),fmpq(1),fmpq(2)))for j in range(d))for _ in range(cap//2)]
     for t in opt:
       if not any(t):continue
       L=[[sum(u*r[1][k][i]for u,r in zip(t,D0,strict=True))for i in range(a)]for k in range(n)]
       A0=[[x+w for x,w in zip(U,V,strict=True)]for U,V in zip(A,L,strict=True)]
       M=nmod_mat(n,n,pr)
       for i in range(n):M[i,i]=1
       for x,V in zip(t,D0,strict=True):
           if x:M+=rational_mod(fmpq(x),pr)*V[5]
       key=[P,list(map(str,t))]
       test(A0,M,key)
       # A component which is affine-constant keeps its old normalization at infinity.
       if all(x in [0,-1,1]for x in t) and any(t):
           tag=tuple(v for W in L for v in W)
           norm=next((x for x in tag if x),None)
           tag=None if norm is None else ('infinity',tuple(x/norm for x in tag))
           if tag is not None and tag not in done:done.add(tag);full(L,key,True)
     print('family',P,'dim',O.ncols(),'stats',stats,time.perf_counter()-t0,flush=True)
     (p/f'F342-ORLY74-C-FIXED-JOINT-PENCILS-cap{cap}.json').write_text(json.dumps(dict(joint_charts=F,records=R,stats=stats,best=best,seconds=time.perf_counter()-t0,
       scope='Exact joint Krylov sufficient condition; finite rational/signed infinity palette. A finite regular chart with good modular determinant and no proportional pair dyad or zero factor need not be materialized. Joint cases not proved exhaustive over Q.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
