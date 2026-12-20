"""Local two-square-class screens for the finite-slope discriminant quartic."""
from itertools import product
from pathlib import Path
from math import gcd
from functools import reduce
import sympy as s
import json,time,sys
def sf(n):
 return (-1 if n<0 else 1)*__import__('math').prod(int(p)for p,k in s.factorint(abs(n)).items()if k%2)
def run(w):
 x=s.symbols('x')
 P0=(w-4,0,-w);Q0=(w**3-10*w*w+29*w-20,-8*w*(w-4),-(w**3+2*w*w-27*w))
 p0,q0=[reduce(gcd,R)for R in (P0,Q0)]
 P=tuple(z//p0 for z in P0);Q=tuple(z//q0 for z in Q0)
 k0=sf(w*(w-4)*p0*q0)
 poly=lambda R:R[0]*x*x+R[1]*x+R[2]
 res=int(s.resultant(poly(P),poly(Q),x));primes=sorted(map(int,s.factorint(abs(k0*res))))
 d0=sorted({a*__import__('math').prod(b for b,z in zip(primes,r)if z)for a in (-1,1)for r in product((0,1),repeat=len(primes))})
 e0={d:sf(k0*d)for d in d0}
 def charts(p,k):
  m=p**k
  F=lambda R,x,y: R[0]*x*x+R[1]*x*y+R[2]*y*y
  return m,[(F(P,a,1)%m,F(Q,a,1)%m)for a in range(m)]+[(F(P,1,b)%m,F(Q,1,b)%m)for b in range(0,m,p)]
 print(w,'normalized',P,Q,k0,'resultant',res,'primes',primes,'classes',d0,flush=True)
 O={}
 for p,cap in ((2,13),(3,8),(5,5),(7,5),(11,4),(13,4),(17,3),(19,3),(23,3),(29,3),(31,3),(37,3),(41,2),(43,2),(47,2)):
  if not d0:break
  for k in range(1,cap+1):
   if not d0:break
   mod,L=charts(p,k);V={x*x%mod for x in range(mod)}
   for d in d0[:]:
    e=e0[d]
    A={d*x%mod for x in V};B={e*x%mod for x in V}
    if not any(a in A and b in B for a,b in L):
      O[d]=(e,p,k,len(L));d0.remove(d);print('exclude',d,e,p,k,flush=True)
  print('survivors after',p,d0,flush=True)
 Path(f'B-E35-CROWN{w}-UNWEIGHTED-TWO-FACTOR-LOCAL-DESCENT.json').write_text(json.dumps(dict(width=w,normalized=[P,Q,k0],resultant=res,prime_set=primes,excluded=O,remaining=d0),indent=2)+'\n')
if __name__=='__main__':
 for w in map(int,sys.argv[1:]):run(w)
