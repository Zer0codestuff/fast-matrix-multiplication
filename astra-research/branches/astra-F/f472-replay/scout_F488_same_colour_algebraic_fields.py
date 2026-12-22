"""Try coherent exact small-field lift of the half-frozen p-adic CP decomposition."""
from pathlib import Path
from flint import fmpz_poly
from collections import Counter
import json
p=Path(__file__).parent
P=p/'scout_F473_odd_prime_algebraic_core_shapes.py'
raw=P.read_text()
a=raw.index('def short'); b=raw.index('Y=[]',a)
D=globals().copy();exec('from math import gcd,lcm\nfrom fractions import Fraction as Q\nfrom flint import fmpz_mat, fmpz_poly\n'+raw[a:b],D)
K=json.loads((p/'scout_F484_middle_same_colour_flag_hensel_p7_d125.json').read_text())
for e in K:
 Z=e['result'];X=list(map(int,Z['raw']));M=int(Z['modulus'])
 A=[D['rel'](x,M,dmax=7,bits=40)for x in X]
 print(e['group'],e['axis'],Counter(len(z)-1 if z else None for z in A),flush=True)
 zz=[]
 for i,z in enumerate(A):
  if not z or len(z)<3:continue
  C=[D['genrel'](x,X[i],M,len(z)-1,bits=46)for x in X]
  n=sum(q is None for q in C)
  if i%10==0 or n<10:print('coordinate',i,'polynomial',z,'unrecovered',n,flush=True)
  if n==0:
   zz.append(dict(group=e['group'],axis=e['axis'],generator=i,minimal_polynomial=z,coordinate_polynomials=C))
   break
 (p/'scout_F488_same_colour_algebraic_fields.json').write_text(json.dumps(zz,indent=2,default=str)+'\n')
