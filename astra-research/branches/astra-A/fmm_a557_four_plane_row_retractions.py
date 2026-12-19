"""Charge support losses when extending a four-plane to contain a full output row or column."""
from pathlib import Path
from itertools import product,combinations
import argparse,collections,json,time
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a546_recursive_support_loss_for_exceptional_quotients import compact,project,base
from fmm_a548_small_rank_exact_full_rect_cover import cover
from fmm_a545_exceptional_quotient_capacity_lower_bounds import flag,rank,ix

def cube(E):
 B=eliminate(E);J=[i for i in range(9)if i not in B]
 def cv(x):return sum(((normal(x,B)>>p)&1)<<i for i,p in enumerate(J))
 V=[(1<<(2*i+t),cv(1<<(3*i+j)),1<<(2*j+t))for i,j,t in product(range(3),range(3),range(2))]
 return [x for x in V if all(x)],cv

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('obstructions',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=65);a=P.parse_args()
 Todo={int(r.split()[1])for r in a.obstructions.read_text().splitlines()if r.startswith('CLASS ') and int(r.split()[7])<10}
 R=[];start=time.monotonic()
 for l in a.source.read_text().splitlines():
  if not l.startswith('ORBIT '):continue
  i,*Q=map(int,l.split()[1:]);E=Q[:4];n=Q[4]
  if i not in Todo:continue
  T,cv=cube(E);_,D0=compact(T,[6,5,6]);by=collections.Counter();W=[];cert=None
  for k,x in product((0,2),range(1,8)):
   L=[sum(1<<(3*u+b if k==0 else 3*b+u)for u in ix(x))for b in range(3)]
   B=eliminate([cv(t)for t in L]);e=len(B)
   if e==0:by['already_row']+=1
   if e>2:continue
   U,D=project(T,[6,5,6],1,tuple(B.values()));g=D0[k]-D[k]
   assert g>=0
   low=base(U,D);r=9-g
   if low+g>=10:res='flattening';
   elif g>=2 and max(sorted(D)[:2])<=5 and r-max(D)<=2:
    res=cover(U,D,r,150000)
   else:res='skip'
   by[res]+=1
   w=dict(axis=k,x=x,V_kernel=sorted(B.values()),row_intersection=3-e,dims=D,gain=g,leaf_lower=low,leaf_at_most=r,result=res);W.append(w)
   if res in ('flattening','unsat'):cert=w;break
  q=dict(id=i,E=E,orbit=n,done=bool(cert),certificate=cert,checks=W,statuses=dict(by));R.append(q);print(i,E,n,cert,dict(by),flush=True)
  if time.monotonic()-start>a.seconds:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),records=R,scope='For a row-line x, quotient the remaining output by x⊗F2^3, or transpose. Hold exact U or W modal rank loss against the original. Rank-atom cover uses complete actual rectangle grade census whenever its cap finishes.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
