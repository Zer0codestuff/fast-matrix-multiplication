"""A different 55→macro construction: split each common-output matrix by four complementary inner planes."""
from pathlib import Path
from itertools import product,combinations
from functools import reduce
import argparse,json,collections,random
from fractions import Fraction
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,read_json,primitive,pairs
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def group(T):
 B={};V={}
 for u,v,w in T:
  x=tuple(primitive(v));r=next(j for j,v0 in enumerate(x)if v0);
  if x[r]<0:x=tuple(-j for j in x)
  h=Fraction(v[r])/x[r];
  if x not in B:B[x]=[[Fraction(0)for _ in range(24)]for _ in range(24)];V[x]=0
  V[x]+=1
  H=B[x];
  for i,t in enumerate(u):
   if t:
    for j,z in enumerate(w):
     if z:H[i][j]+=h*t*z
 return B,V

def bit_group(H):
 full=primitive([x for row in H for x in row]);return [sum((full[24*i+j]&1)<<i for i in range(24))for j in range(24)]

def weights(data,axis):
 D=[bit_group(A if axis==0 else list(map(list,zip(*A))))for A in data];Y=[]
 for m in D:
  L=[(0,0,0)];
  for j in range(1,256):
   i=(j&-j).bit_length()-1;w=L[j^(1<<i)];L.append(tuple(y^m[8*g+i]for g,y in enumerate(w)))
  Y.append(L)
 out={};
 for i,j in combinations(range(1,256),2):
  k=i^j
  if k<j:continue
  sum0=sum(rank(R[i]+R[j])for R in Y);out[i,j,k]=sum0
 assert len(out)==10795
 return Y,out

def qq_exact(data,P,axis=0):
 from flint import fmpq_mat
 C=[];cost=0
 for H in data:
  M=H if axis==0 else list(map(list,zip(*H)));
  for i,j in P:
   Z=[[sum(r[g*8+k]*((x>>k)&1)for k in range(8))for g,x in product(range(3),(i,j))]for r in M];w=fmpq_mat([[str(z)for z in row]for row in Z]).rank();C.append(w);cost+=w
 return cost,C

def find(out,limit,seconds):
 import time
 start=time.monotonic();L=sorted((z,p)for p,z in out.items());cheap=[p for w,p in L if w+(3*L[0][0])<=limit];best=10000;hit=None;ct=[0]*4;
 def choose(i,used,spent,P):
  nonlocal best,hit
  if time.monotonic()-start>seconds:return
  r=len(P)
  if r==4:
   if spent<best:best=spent;hit=P.copy();
   return
  for n in range(i,len(L)):
   w,z=L[n]
   if spent+(4-r)*w>min(best-1,limit):break
   a,b,c=z;A=(1<<a)|(1<<b)|(1<<c)
   if used&A:continue
   ct[r]+=1
   xx=used;W=used
   while xx:
    j=(xx&-xx).bit_length()-1;xx^=1<<j;W|=1<<(j^a)|1<<(j^b)|1<<(j^c)
   choose(n+1,W,spent+w,P+[z]);
 return choose(0,1,0,[]),(best,hit,ct,time.monotonic()-start,cheap)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--alt',type=Path,action='append',default=[]);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();R=[]
 for f in [a.source]+a.alt:
  T=read_mpl(f)if f.suffix=='.mpl'else read_json(f);B,V=group(T);data=list(B.values());
  for axis in (0,1):
   Y,D=weights(data,axis);mi=min(D.values());C=collections.Counter(D.values());z,search=find(D,59,a.seconds);best,H,count,elapsed,cheap=search;
   # Cheap lattice-compatible coordinate directions tested exactly over Q; these are not a complete rational census.
   Q=[];
   for P in pairs(list(range(8))):
    E=[]
    for m in P:
     x,y=sorted(1<<j for j in ix(m));E.append((x,y))
    Q.append((sum(D[x,y,x^y]for x,y in E),E))
   Q.sort();R0=dict(source=str(f),axis=axis,groups=len(B),linear_head_mult_hist=sorted(collections.Counter(V.values()).items()),min_plane_mod2=mi,universal_q_4plane_lower=4*mi,mod2_hist=sorted(C.items()),search_below60=dict(upper=None if best==10000 else best,hit=H,nodes=count,seconds=elapsed,cheap=len(cheap)),coordinate_best_binary_lower=Q[0]);
   if H:
    Q0=[tuple(p[:2])for p in H];R0['lift_hit_cost']=qq_exact(data,Q0,axis)[0]
   print({k:v for k,v in R0.items()if k not in ('mod2_hist',)},flush=True);R.append(R0)
 with a.out.open('x')as fp:json.dump(dict(schemes=R,scope='For any output-line group matrix H_g of the collapsed algorithm, splitting H_g on each inner color plane E_s yields exact macro using sum rk(H_g restricted to I3⊗E_s), no need to retain original individual WU dyads. Primitive rational matrices reduced modulo 2 give a lower bound for each rational saturated 2-plane. Direct-sum partition search uses binary planes only; independent minima remain valid for Q even when reductions of a rational decomposition are no longer complementary. Finite timeout explicitly recorded.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
