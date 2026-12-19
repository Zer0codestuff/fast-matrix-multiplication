"""Independent exact trace-identity verification of the full 160-product construction."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from pathlib import Path
import gzip,hashlib,json
P=Path(__file__).parent
p=P/'8x3x9_m160_Q.txt.gz';raw=gzip.decompress(p.read_bytes());lines=raw.decode().splitlines();_,m,n,k,r=lines[0].split();m,n,k,r=map(int,(m,n,k,r));assert (m,n,k,r)==(8,3,9,160) and r==len(lines)-1
S=defaultdict(int);T=[]
for l in lines[1:]:
 f=iter(map(int,l.split()));w=F(next(f),next(f));cols=[]
 for cap in (m*n,n*k,k*m):
  cnt=next(f);z=[(next(f),next(f)) for j in range(cnt)];assert cnt and all(0<=i<cap and v for i,v in z) and len({i for i,v in z})==cnt;cols.append(z)
 assert next(f,None) is None;T.append(cols)
 for (i,u),(j,v),(h,o) in product(*cols):S[i,j,h]+=w*u*v*o
N=0
for i,j,h in product(range(m*n),range(n*k),range(k*m)):
 x,a=divmod(i,n);b,y=divmod(j,k);z,c=divmod(h,m);v=S[i,j,h];assert v==int(x==c and a==b and y==z);N+=1
# Audit for simple dependency eliminations on a single pair of coefficient factors.
# Full column rank mod 101 proves full column rank over Q; it is NOT a global rank lower bound.
rs=[]
for d in range(3):
 pvt={};dims=(m*n,n*k,k*m);d1=(d+1)%3
 for cols in T:
  V={a*dims[d1]+b:u*v%101 for (a,u),(b,v) in product(cols[d],cols[d1]) if u*v%101}
  while V:
   i=min(V);x=V[i];
   if i not in pvt:
    inv=pow(x,-1,101);pvt[i]={j:val*inv%101 for j,val in V.items()};break
   for j,val in pvt[i].items():
    z=(V.get(j,0)-x*val)%101
    if z:V[j]=z
    else:V.pop(j,None)
 rs.append(len(pvt))
print(json.dumps(dict(shape=[m,n,k],rank=r,full_coefficients=N,nonzero_target_coefficients=m*n*k,violations=0,mod101_pair_ranks=rs,sha256_raw=hashlib.sha256(raw).hexdigest()),indent=2))
