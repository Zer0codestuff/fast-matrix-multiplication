"""Reproducible fractional lower certificates for four identical coupled six-term packets."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import argparse,collections,json,time
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor,koszul,mul
from fmm_a546_recursive_support_loss_for_exceptional_quotients import compact,project
from fmm_a545_exceptional_quotient_capacity_lower_bounds import flag

TARGET=Fraction(23,4)
def try_bound(T,D,depth=0,all_proj=False):
 b=max(Fraction(D[0]),Fraction(D[2]),Fraction(3*D[1],4));R={'shape':D,'lower':str(b),'method':'flatten','copy_grade_output_scale':'3/4'}
 for k in (1,):
  i,j=(k+1)%3,(k+2)%3
  if D[i]!=D[j]:continue
  sz=D[i];M=[tuple(xor(t[j]for t in T if t[i]>>p&1 and (t[k]&f).bit_count()%2)for p in range(sz))for f in range(1,1<<D[k])]
  bases=[(q,B)for q,B in enumerate(M,1)if rank(B)==sz]
  for q,B in bases[:4]:
   P={xor(B[j]for j in ix(u)):u for u in range(1<<sz)};I=[P[1<<p]for p in range(sz)];U=[mul(I,m)for m in M];
   for (x,C),(y,E) in combinations(enumerate(U,1),2):
    k0=rank([a^b for a,b in zip(mul(C,E),mul(E,C))]);v=sz+Fraction(k0,2)
    if v>b:b=v;R={'shape':D,'lower':str(b),'method':'commutator','axis':k,'base':q,'left':x,'right':y,'comm_rank':k0}
    if b>TARGET:return b,R
 B=list(zip(*T));
 for k in range(3):
  i,j=(k+1)%3,(k+2)%3;d=D[k]
  opts=[(d,tuple(1<<p for p in range(d)),B[k])]
  if all_proj:
   for c in range(3,d):
    for H in flag(d,c):opts.append((c,H,[sum(((x&p).bit_count()%2)<<j for j,p in enumerate(H))for x in B[k]]))
  for d1,H,V in opts:
   if d1<3:continue
   from math import comb
   for p in range(1,d1-1):
    if k==1:r=4*koszul(B[i],V,B[j],D[i],d1,D[j],p)
    else:
     def lift_other(x,a,b):
      if a!=1:return x<<(D[a]*b)
      return x<<(D[a]*b)if b<3 else x|(x<<D[a])|(x<<(2*D[a]))
     L=[lift_other(x,i,b)for b in range(4)for x in B[i]]
     W=[lift_other(x,j,b)for b in range(4)for x in B[j]]
     r=koszul(L,V*4,W,D[i]*(3 if i==1 else 4),d1,D[j]*(3 if j==1 else 4),p)
    v=Fraction(r,4*comb(d1-1,p))
    if v>b:b=v;R={'shape':D,'lower':str(b),'method':'wedge','axis':k,'projection':H,'p':p,'global_wedge_rank':r}
    if b>TARGET:return b,R
 return b,R

def main():
 P=argparse.ArgumentParser();P.add_argument('seeds',type=Path);P.add_argument('orbits',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=75);a=P.parse_args()
 L=a.seeds.read_text().splitlines();S=[[tuple(map(int,x.split()))for x in L[1+15*i:1+15*(i+1)]]for i in range(int(L[0]))];R=[];t=time.monotonic()
 for l in a.orbits.read_text().splitlines():
  if not l.startswith('ORBIT '):continue
  id,s,m,ku,kv,kw,n=map(int,l.split()[1:]);Z=[S[s][i]for i in ix(m)];T,D=compact(Z,[6,9,6]);b,C=try_bound(T,D,all_proj=True);G=[]
  if b<=TARGET:
   for k in range(3):
    for d in (1,2):
     if D[k]<=d:continue
     for E in flag(D[k],d):
      Y,F=project(T,D,k,E);g=max((D[i]-F[i])*Fraction(3 if i==1 else 4,4)for i in range(3)if i!=k)
      if not g:continue
      G.append((max(Fraction(F[0]),Fraction(F[2]),Fraction(3*F[1],4))+g,g,k,E,Y,F))
   G.sort(key=lambda z:(-z[0],-z[1],sum(z[-1])))
   for q,g,k,E,Y,F in G:
    w,L0=try_bound(Y,F,all_proj=True)
    if w+g>b:b=w+g;C={'method':'support_retraction','shape':D,'lower':str(b),'section_axis':k,'kernel':E,'gain':str(g),'leaf':L0}
    if b>TARGET:break
  q=dict(id=id,seed=s,slots=list(ix(m)),weight=n,dims=D,lower=str(b),rank24=b>TARGET,factors=T,certificate=C);R.append(q);print(id,D,n,b,C['method'],flush=True)
  if time.monotonic()-t>a.seconds:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.orbits),records=R,scope='Four copies of the same selected tensor with shared output D4. Ordinary/Koszul/commutator ranks are fractional lower certificates multiplied by four, then rounded; a support-drop retraction charges actual lost dimensions in another mode per copy, not a local rounded estimate. Absence of closure is only a target for construction.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
