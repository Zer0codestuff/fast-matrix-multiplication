"""Certify exceptional binary three-output quotient ranks by exact substitution/Koszul branches."""
from pathlib import Path
from itertools import product
import argparse,json,collections,time
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,koszul
from fmm_a478_coupled_macro_substitution_closure import compact

def cube(E):
 J=eliminate(E);Q0=[normal(1<<p,J)for p in range(9)];d,Y=compact(Q0);assert d==6
 return [(1<<(2*i+k),Y[3*i+j],1<<(2*j+k))for i,j,k in product(range(3),range(3),range(2))if Y[3*i+j]]

def project(T,D,k,alpha,t):
 assert (alpha&t).bit_count()%2;p=(alpha&-alpha).bit_length()-1
 def cv(x):
  x^=t if (alpha&x).bit_count()%2 else 0
  return (x&((1<<p)-1))|((x>>(p+1))<<p)
 R=[]
 for z in T:
  x=cv(z[k]);
  if x:R.append(tuple(x if j==k else y for j,y in enumerate(z)))
 Y=D.copy();Y[k]-=1;return R,Y

def K(T,D,k):
 p0=(k+1)%3;p1=(k+2)%3;B=list(zip(*T));return koszul(B[p0],B[k],B[p1],D[p0],D[k],D[p1],2)

def best1(T,cap,deadline):
 r0=[6,6,6];Q=[];cnt=0;
 for k in range(3):
  for a in list(1<<b for b in range(6))+[b for b in range(1,64)if b.bit_count()>1]:
   R=[];H=collections.Counter();
   for t in range(1,64):
    if not(a&t).bit_count()%2:continue
    T1,D=project(T,r0,k,a,t);v=K(T1,D,k);H[v]+=1;cnt+=1;
    if v<55:R.append((t,v));
   z=dict(axis=k,alpha=a,outcomes=sorted(H.items()),defects=R);Q.append(z)
   if not R:return Q,cnt
   if len(Q)>=cap or time.monotonic()>deadline:return Q,cnt
 return Q,cnt

def live_slice(T,D,k,a):
 p,q=(k+1)%3,(k+2)%3;v=0
 for z in T:
  if (z[k]&a).bit_count()%2:v^=sum(z[p]<<(D[p]*j)for j in ix(z[q]))
 return bool(v)

def second(T,D,k0,deadline):
 cnt=0;full=[];Z=[]
 for k in range(3):
  if k==k0:continue
  for a in list(1<<b for b in range(6))+[b for b in range(1,64)if b.bit_count()>1]:
   if not live_slice(T,D,k,a):continue
   R=[];H=collections.Counter();
   for t in range(1,64):
    if not(a&t).bit_count()%2:continue
    T1,D1=project(T,D,k,a,t);u=K(T1,D1,k0);v=u if u>=49 else K(T1,D1,k);m=max(u,v);H[m]+=1;cnt+=1
    if m<49:
     R.append([t,m]);break
   Q=dict(axis=k,alpha=a,checked=sum(H.values()),profile=sorted(H.items()));
   if not R:return Q,cnt
   Z+=R
   if time.monotonic()>deadline:return None,cnt
 return None,cnt

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=125);a=p.parse_args();L=a.source.read_text().splitlines();Q=[];Dmax=time.monotonic()+a.seconds
 for ll in L:
  if not ll.startswith('ORBIT '):continue
  x,y,z,n=map(int,ll.split()[1:]);T=cube([x,y,z]);first,N=best1(T,189,Dmax);first.sort(key=lambda z:(len(z['defects']),z['axis'],z['alpha']));best=first[0];ret=None;attempts=0;
  if not best['defects']:ret=dict(first=best,second=[])
  else:
   for best in first[:16]:
    R=[];axis,alpha=best['axis'],best['alpha'];good=True
    for t,v in best['defects']:
     T1,D=project(T,[6,6,6],axis,alpha,t);q,n0=second(T1,D,axis,Dmax);attempts+=n0
     if q is None:good=False;break
     R.append([t,q]);
    if good:ret=dict(first=best,second=R);break
    if time.monotonic()>Dmax:break
  out=dict(E=[x,y,z],orbit=n,verified_lower=11 if ret else None,initial_flags=len(first),initial_matrices=N,second_matrices=attempts,first_best=first[0],certificate=ret);Q.append(out);print(out['E'],n,out['verified_lower'],'defects',len(out['first_best']['defects']),'first',N,'second',attempts,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),records=Q,certified_orbits=sum(x['verified_lower']==11 for x in Q),scope='For a concise binary tensor and nonzero functional, there is some one-term substitution projection giving rank≤r−1. Exhaust all 32 projections for a chosen functional. Koszul rank≥55 on 5×6×6 means rank≥10. A second substitution in a different mode with Koszul rank≥49 on 5×5×6 means rank≥9, enough to rescue a failed first branch. All certificates actual field arithmetic; unconfirmed orbits not classified.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
