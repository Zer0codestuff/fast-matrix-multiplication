from pathlib import Path
from math import gcd,lcm
from fractions import Fraction
import sys
from F258_stock_arithmetic_exact_beam import get

out=[]
for src in sys.argv[1:]:
 q,T=get(src);assert q==(2,6,8),q
 I=[]
 for R in T:
  assert all(len(W)==d for W,d in zip(R,(12,48,16),strict=True))
  coeff=Fraction(1);J=[]
  for U in R:
   Z=list(map(lambda x:Fraction(str(x)),U));den=lcm(*(x.denominator for x in Z));V=[int(x*den) for x in Z];w=gcd(*V);assert w
   coeff*=Fraction(w,den);J.append([x//w for x in V]);
  if coeff.denominator!=1:break
  J[2]=[x*coeff.numerator for x in J[2]];I.append(J)
 if len(I)!=len(T):
  print('nonintegral',src);continue
 if max(abs(x) for J in I for S in J for x in S)>8:
  print('skipped large entries',src);continue
 out.append((src,I))
 print(len(I),src)
assert out
with open('F508-ORLY-INTEGER-PLUS-SEEDS.txt','w') as f:
 print(len(out),file=f)
 for src,I in out:
  print(len(I),file=f)
  for J in I:print(*[u for f in J for u in f],file=f)
