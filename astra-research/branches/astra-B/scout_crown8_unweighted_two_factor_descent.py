"""Small modular square-class certificates for two explicit quadratics."""
from itertools import product
from pathlib import Path
import sympy as s
import json,time,sys
def run():
 x=s.symbols('x');P=x*x-2;Q=21*x*x-64*x-106
 res=int(s.resultant(P,Q,x));primes=sorted(map(int,s.factorint(2*res)))
 d0=[a*__import__('math').prod(b for b,z in zip(primes,r)if z)for a in (-1,1)for r in product((0,1),repeat=len(primes))]
 def charts(p,k):
  m=p**k
  return m,[(x*x-2,g)for x in range(m)if (g:=(21*x*x-64*x-106)) or True]+[(1-2*y*y,21-64*y-106*y*y)for y in range(0,m,p)]
 print(res,primes,d0,flush=True)
 O={}
 for p,cap in ((2,13),(3,8),(5,5),(7,5),(11,4),(13,4),(17,3),(19,3),(23,3),(29,3),(31,3),(37,3),(41,2),(43,2),(47,2)):
  for k in range(1,cap+1):
   if not d0:break
   mod,L=charts(p,k);V={x*x%mod for x in range(mod)}
   for d in d0[:]:
    e=d//2 if d%2==0 else 2*d
    A={d*x%mod for x in V};B={e*x%mod for x in V}
    if not any(a%mod in A and b%mod in B for a,b in L):
      O[d]=(p,k,len(L));d0.remove(d);print('exclude',d,e,p,k,flush=True)
  print('survivors after',p,d0,flush=True)
 Path('B-E35-CROWN8-UNWEIGHTED-TWO-FACTOR-LOCAL-DESCENT.json').write_text(json.dumps(dict(resultant=res,prime_set=primes,excluded=O,remaining=d0),indent=2)+'\n')
if __name__=='__main__':run()
