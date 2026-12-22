#!/usr/bin/env python3
"""Find unit monomial as one native coefficient or signed sum of two, in all 144 legs."""
from pathlib import Path
import json,hashlib
import sympy as s
def main():
 P=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(P.read_text())['slot_factors'];x,y=s.symbols('x y');O=[]
 for a in range(3):
  b=(a+1)%3
  unit_list=[x,x-1,y,y-1]
  def unit(v):
   if not v:return None
   c,ks=s.factor_list(v)
   if abs(c)!=1:return None
   pow=[0]*4
   for f,e in ks:
    if f not in unit_list:return None
    t=unit_list.index(f)
    if t==1 and a==1 or t==3 and b==1:return None
    pow[t]=e
   assert s.expand(v)==int(c)*s.expand(x**pow[0]*(x-1)**pow[1]*y**pow[2]*(y-1)**pow[3])
   return int(c),pow
  for h,W in enumerate(D):
   C=W[a];e=C[0][0];assert all(k==e for k,F in C)
   F=[sum(v*x**k[a]*y**k[b]for k,v in c)for _,c in C]
   cand=[(i,-1,0,F[i])for i in range(16)]
   cand.extend((i,j,t,F[i]+t*F[j])for i in range(16)for j in range(i+1,16)for t in (1,-1))
   for i,j,z,f in cand:
    g=unit(f)
    if g is None:continue
    O.append(dict(slot=h,axis=a,first=i,second=j,coefficient_second=z,signed_numerator_unit=g,
            denominator=e));break
   else:raise ValueError((a,h))
 assert len(O)==144
 f=Path('verify-D1090-DPS48-every-leg-split-unit.json')
 q=json.dumps(dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),leg_checks=len(O),
                  single_coefficient=sum(z['second']==-1 for z in O),witnesses=O),indent=2)+'\n';f.write_text(q)
 print('144 legs, single coefficient',sum(z['second']==-1 for z in O),hashlib.sha256(q.encode()).hexdigest())
if __name__=='__main__':main()
