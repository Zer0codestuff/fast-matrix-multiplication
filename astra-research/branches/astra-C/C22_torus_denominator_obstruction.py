"""Direct supporting-loop certificates against integralizing a fixed scheme by diagonal MM stabilizers."""
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
import json,sys,math
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense

def valuation(n,p):
 c=0
 while n%p==0:n//=p;c+=1
 return c

def run(path):
 s,D=wire_read(path);m,n,q=s;lc=math.lcm(*(r[0].denominator for r in D));Q=lc;primes=[];i=2
 while i*i<=Q:
  if Q%i==0:primes.append(i);Q//=i**valuation(Q,i)
  i+=1
 if Q>1:primes.append(Q)
 ans={};
 for rid,R in enumerate(D):
  w,A,B,C=R;need=[p for p in primes if p not in ans and w.denominator%p==0]
  if not need:continue
  Bb=defaultdict(list);Cc=dense(C)
  for g,c in dense(B).items():j,k=divmod(g,q);Bb[j].append((k,c))
  for f,a in dense(A).items():
   i,j=divmod(f,n)
   for k,b in Bb.get(j,[]):
    z=Cc.get(k*m+i)
    if z is None:continue
    w0=w*a*b*z
    for p in need:
     if p in ans:continue
     if w0.denominator%p==0:ans[p]=dict(term=rid,loop=[i,j,k],coeff=str(w0),valuation=-valuation(w0.denominator,p))
   if len(ans)==len(primes):break
  if len(ans)==len(primes):break
 out=dict(input=path.name,shape=s,rank=len(D),denominator=lc,primes=primes,obstructed=ans,others=[p for p in primes if p not in ans]);
 (BASE/f'C-FMM-33-torus-denominators-{path.name.split("_")[0]}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

if __name__=='__main__':
 for file in sys.argv[1:]:run(Path(file))
