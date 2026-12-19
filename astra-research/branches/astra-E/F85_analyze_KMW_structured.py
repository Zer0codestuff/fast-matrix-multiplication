"""Independent exact trace and grouped-leg atlas for the KMW primary expressions."""
from collections import Counter, defaultdict
from itertools import product
import hashlib, json, math, re, sys
from pathlib import Path
from F84_multileg_convex_group_atlas import choose,bits
P=Path(__file__).parent

def do(n,f):
   X=[]; raw=f.read_bytes(); text=raw.decode(); A=['a','b','c'];q=n*n
   for line in text.splitlines():
      if not line.strip():continue
      F=re.findall(r'\(([^()]*)\)',line.replace(' ',''));assert len(F)==3
      terms=[]
      for L,c in zip(F,A,strict=True):
         Z={}
         for s,a,i,j in re.findall(r'([+-]?)(\w)([1-9])([1-9])',L):
            assert a==c and 1<=int(i)<=n and 1<=int(j)<=n
            idx=(int(i)-1)*n+(int(j)-1);assert idx not in Z;Z[idx]=-1 if s=='-' else 1
         assert Z;terms.append(Z)
      X.append(terms)
   S=defaultdict(int)
   for T in X:
      for (a,u),(b,v),(c,w) in product(*(x.items() for x in T)):S[a,b,c]+=u*v*w
   assert all(S[a,b,c]==bool(a%n==b//n and b%n==c//n and c%n==a//n) for a,b,c in product(range(q),repeat=3))
   u=defaultdict(list); J=[]
   for i,T in enumerate(X):
      for h,U in enumerate(T):
         v=U[min(U)];u[h,tuple(sorted((j,k*v)for j,k in U.items()))].append(i)
   for (h,key),G in u.items():
      if len(G)>1:J.append((sum(1<<j for j in G),h))
   z,groups,big,states,c=choose(J,.92);assert not big
   R=dict(file=f.name,sha=hashlib.sha256(raw).hexdigest(),rank=len(X),exact_all_Brent=q**3,mismatches=0,all_candidate_counts=[dict(Counter(g.bit_count() for g,k in J if k==h)) for h in range(3)],optimizing_group_counts=[dict(Counter(g.bit_count() for k,g in groups if k==h)) for h in range(3)],profile=[(h,list(bits(g))) for h,g in groups],states=states)
   print({k:v for k,v in R.items() if k!='profile'},flush=True);return R
if __name__=='__main__':
 J=[do(n,P/f'F83-KMW-{f}.exp') for n,f in [(6,'666'),(6,'666r153'),(5,'555')]]
 (P/'F85-KMW-STRUCTURED-FIXTURES-EXACT-ATLAS.json').write_text(json.dumps(J,indent=2)+'\n')
