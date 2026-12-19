"""Find and check a rational 18-ray, 9-context parity design; emit its MM factors."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,gzip,sys
P=Path(__file__).parent

def find():
 V=[v for v in product((-1,0,1),repeat=4)if any(v) and next(x for x in v if x)==1]
 B=[z for z in combinations(range(len(V)),4)if all(sum(x*y for x,y in zip(V[i],V[j]))==0 for i,j in combinations(z,2))]
 assert (len(V),len(B))==(40,32);T={};h=1<<len(V)
 for i,z in enumerate(B):
  x=h+sum(1<<j for j in z);y=1<<i
  while x:
   k=x&-x
   if k not in T:T[k]=(x,y);break
   a,b=T[k];x^=a;y^=b
 x,y=h,0
 while x:
  a,b=T[x&-x];x^=a;y^=b
 Chosen=[z for i,z in enumerate(B)if y>>i&1];C=Counter(v for z in Chosen for v in z);assert len(Chosen)==9 and len(C)==18 and set(C.values())=={2}
 ids=sorted(C);nv=[V[i]for i in ids];basis=[[ids.index(i)for i in z]for z in Chosen];return nv,basis

def check(R,B):
 contexts=[tuple(j for j,z in enumerate(B)if i in z)for i in range(len(R))];assert all(len(z)==2 for z in contexts)
 norm=[sum(x*x for x in z)for z in R];assert set(norm)<=set([1,2,4]);T=defaultdict(Q);checked=0
 for j,q in enumerate(B):
  assert all(len(q)==4 and q.count(i)==1 for i in q)
  for x,y in product(range(4),repeat=2):assert sum(Q(R[i][x]*R[i][y],norm[i])for i in q)==int(x==y);checked+=1
 # FMMQ1 factor order (4,9,1) with output trace vector indexed by external row.
 for i,u in enumerate(R):
  for j in contexts[i]:
   for x,y in product(range(4),repeat=2):T[x*9+j,j,y]+=Q(u[x]*u[y],norm[i]);
 for A,j,y in product(range(36),range(9),range(4)):x,k=divmod(A,9);assert T[A,j,y]==int(k==j and x==y)
 return dict(rays=R,bases=B,contexts=contexts,norm_squared=norm,integer_numerators_only=True,context_equations=checked,tensor_equations=36*9*4)

def material(J):
 def vec(t):z=[(i,x)for i,x in t if x];return ' '.join(map(str,[len(z),*(n for p in z for n in p)]))
 T=['FMMQ1 4 9 1 36']
 for i,u in enumerate(J['rays']):
  for j in J['contexts'][i]:T.append(f"1 {J['norm_squared'][i]} {vec((9*x+j,v)for x,v in enumerate(u))} 1 {j} 1 {vec(enumerate(u))}")
 raw=('\n'.join(T)+'\n').encode();J['sha256_uncompressed']=hashlib.sha256(raw).hexdigest();return raw
if __name__=='__main__':
 J=check(*find());B=material(J);print(json.dumps(J,indent=2));
 if len(sys.argv)>1:Path(sys.argv[1]).write_bytes(gzip.compress(B,mtime=0))
