"""Explore quotient paths charging genuine loss in other modal support plus independent lower bounds."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,time,random
from fmm_a542_exceptional_three_output_quotient_rank11_flags import cube
from fmm_a545_exceptional_quotient_capacity_lower_bounds import flag
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,koszul
from fmm_a548_small_rank_exact_full_rect_cover import cover as small_cover

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def modal(T,D):
 Q=[]
 for k in range(3):
  i,j=(k+1)%3,(k+2)%3;A=[0]*(D[i]*D[j]);
  for z in T:
   for p in ix(z[j]):
    for q in ix(z[i]):A[p*D[i]+q]^=z[k]
  Q.append(sorted(eliminate(A)));
 return Q

def compact(T,D):
 Q=modal(T,D);Y=[len(z)for z in Q];Z=[tuple(sum(((r>>p)&1)<<i for i,p in enumerate(Q[k]))for k,r in enumerate(z))for z in T];C=collections.Counter(z for z in Z if all(z));return [z for z,n in C.items()if n%2],Y

def project(T,D,k,E):
 B=eliminate(E);R0=[j for j in range(D[k])if j not in B];
 def cv(x):
  x=normal(x,B);return sum(((x>>j)&1)<<m for m,j in enumerate(R0));
 Q=[tuple(cv(x)if i==k else x for i,x in enumerate(z))for z in T];G=D.copy();G[k]-=len(E);return compact(Q,G)

def base(T,D,deep=False):
 r=max(D);B=list(zip(*T));
 if not T:return 0
 for k in range(3):
  i,j=(k+1)%3,(k+2)%3;c=D[k];
  for p in [1,2]:
   if c<p+2:continue
   import math
   n=math.comb(c-1,p);r=max(r,(koszul(B[i],B[k],B[j],D[i],c,D[j],p)+n-1)//n);
 if deep and max(D)<=5 and r<8:
  # Full rank-one rectangle, exact only when the quotient enumeration finishes.
  for b in range(r,min(9,r+2)):
   st=small_cover(T,D,b,16000);
   if st=='unsat':r=b+1
   else:break
 return r

def direct_eye(T,D):
 # A four-dimensional output block of rank two-by-two matrix multiplication is recognizable by determinant line.
 return None

def solve(T,D,goal,depth,deadline,stats):
 b=base(T,D,depth==0)
 if b>=goal:return dict(kind='algebraic_flattening',dims=D,lower=b)
 if not depth or time.monotonic()>deadline:return None
 Q=[]
 for k in range(3):
  for n in range(1,min(3,D[k]-1)+1):
   for E in flag(D[k],n):
    T1,D1=project(T,D,k,E);g=max(D[i]-D1[i]for i in range(3)if i!=k)
    if not g:continue
    stats['positive_projections']+=1;b0=max(D1)+g
    if b0>=goal:return dict(kind='dimension_loss',axis=k,kernel=E,dims=D,projected=D1,gain=g,child=dict(kind='flattening',lower=max(D1)))
    Q.append((b0,g,k,E,T1,D1))
  if time.monotonic()>deadline:return None
 Q.sort(key=lambda z:(-z[0],-z[1],sum(z[-1])));
 for b0,g,k,E,T1,D1 in Q[:180]:
  b1=base(T1,D1,True)
  if b1+g>=goal:return dict(kind='dimension_loss',axis=k,kernel=E,dims=D,projected=D1,gain=g,child=dict(kind='algebraic_flattening_or_small_cover',lower=b1))
 for b0,g,k,E,T1,D1 in Q[:75]:
  if time.monotonic()>deadline:break
  ans=solve(T1,D1,goal-g,depth-1,deadline,stats)
  if ans:return dict(kind='dimension_loss',axis=k,kernel=E,dims=D,projected=D1,gain=g,child=ans)
 return None

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=20);a=p.parse_args();R=[]
 for l in a.source.read_text().splitlines():
  if not l.startswith('ORBIT '):continue
  e0,e1,e2,n=map(int,l.split()[1:]);T=cube([e0,e1,e2]);D=[6]*3;stats=collections.Counter();ans=solve(T,D,11,2,time.monotonic()+a.seconds,stats);q=dict(E=[e0,e1,e2],orbit=n,proven_rank11=bool(ans),proof=ans,stats=stats);R.append(q);print(q,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),records=R,scope='Actual F2 tensor quotient paths. Project in one mode, then isolate the lost support dimension in a separate mode by a retraction killing that many original product factors. Accumulated losses are on sequential projected tensors (no double count). Base explicit flattenings or full small rectangle cover flags. Search unsuccessful is incomplete.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
