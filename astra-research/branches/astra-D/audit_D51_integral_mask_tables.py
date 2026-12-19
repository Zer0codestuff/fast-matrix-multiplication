"""Fixed distinct integral outer identities with complete two-level unimodular frontiers."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,lcm,prod
import json,time,sys
from audit_D38_multilevel_outer_flags import flags,read_atom,E,D0

def run():
 J=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M=json.loads(Path('audit_D42_smith_flag_catalog_result.json').read_text())
 C0={(i['source_id'],s['axis']):s['comparisons'][1]['flags']for i in M for s in i['axes']}
 M1=[]
 for h in J:
   i=h['source_id'];m=h['source'];Q=m['shape'];d=D[m['file']]
   if 'Z'not in d['fields']:continue
   T=read_atom(Q,d)
   # An explicit integer tensor scheme may be normalized factorwise; a product weight denominator must cancel.
   from sympy import Matrix
   P=[]
   for V in T:
      R=[];sc=F(1)
      for M in V:
        K=[F(str(w))for w in M];f=lcm(*(x.denominator for x in K));g=gcd(*(int(x*f)for x in K));assert g
        sc*=F(g,f);R.append(M*f/g)
      if sc.denominator!=1:break
      R[0]*=sc.numerator;P.append(R)
   if len(P)!=len(T):
      print(i,Q,'not usable integral normalization',flush=True);continue
   for R in P:
      for M in R:assert all(w.q==1 for w in M)
   U=[];V=[];X0=[];t0=time.perf_counter()
   for j,q in enumerate(Q):
      F0=[[(2**m['rank']-1,[])]]
      for r in range(1,q):
         X1,Stats=flags(P,j,(r,),unit_primes=());F0.append([(K[0],M)for K,M in X1])
      U.append(F0)
      G=C0.get((i,j))
      if G is None and q<=3:G,Z=flags(P,j,tuple(range(1,q)),unit_primes=())
      V.append(G)
   M1.append(dict(source_id=i,source=m,integer_integral_normalization=True,flags=U,complete_flags=V));print(i,Q,[[len(q)for q in U0]for U0 in U],[len(v)if v else 0 for v in V],round(time.perf_counter()-t0,2),flush=True)
   Path('audit_D51_integral_mask_tables_result.json').write_text(json.dumps(M1,indent=2)+'\n')

if __name__=='__main__':run()
