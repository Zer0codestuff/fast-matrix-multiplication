"""Insert the common signed macro gauge into the exact original 313-product decomposition."""
import json,collections,itertools
from fractions import Fraction
from pathlib import Path
from fmm_a507_integer_macro_linear_lift_independent import expand

A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open(A['base']));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
S=json.load(open('FMM-A671-native-signed-15-and-aligned-60-compact-exact.json'))['aligned']
K=[k for c in Q['cores']for k in c['slots']];assert len(K)==len(set(K))==60
def apply(v,P):
 return [sum(a*u[j]for a,u in zip(v,P)if a)for j in range(len(P[0]))]
I=[(apply(c,P[2]),apply(b,P[1]),apply(a,P[0])) for a,b,c in S]
J=[tuple(O[k][i]for k in 'uvw')for i in K]
assert expand(I)==expand(J)
T=[tuple(O[k][i]for k in 'uvw')for i in range(O['m'])]
for j,i in enumerate(K):T[i]=I[j]
assert expand(T)==expand([tuple(O[k][i]for k in 'uvw')for i in range(O['m'])])
S0=tuple(zip(*T));maxc=max(abs(x)for S in S0 for v in S for x in v)
print('coefficient bound',maxc,'local changed',sum(x!=y for x,y in zip(I,J)))
B=collections.Counter(tuple(sum((x&1)<<j for j,x in enumerate(v))for v in t)for t in T)
assert len(B)==313
print('raw direct input',sum(sum(x!=0 for x in t)-1 for plane in S0[:2]for t in plane))
Z=dict(O);Z.update({k:v for k,v in zip('uvw',S0)})
fn='FMM-A675-native-signed-aligned-full-313-exact.json'
with open(fn,'x')as f:json.dump(Z,f,separators=(',',':'));f.write('\n')
print('sha',__import__('hashlib').sha256(Path(fn).read_bytes()).hexdigest())
