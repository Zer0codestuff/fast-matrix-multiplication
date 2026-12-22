"""Explore support and leading pairs of the exact 16-slot binary arc."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_text())['slot_factors']
U=json.loads((p.parent/'f421-replay'/'residual16_binary_exact_projection.json').read_text())['physical_coordinate_slices']
def mul(x,y):
 z=0
 while x:
  t=x&-x;x^=t;z^=y<<(t.bit_length()-1)
 return z
def poww(x,n):
 z=1
 for _ in range(n):z=mul(z,x)
 return z
def xo(A):
 x=0
 for u in A:x^=u
 return x
def val(x):return (x&-x).bit_length()-1 if x else 1<<20
def invh(x,n):
 assert x&1
 y=1
 for j in range(1,n):
  if mul(x,y)>>j&1:y^=1<<j
 return y
def tocoords(f,e,a,t):
 values=[xo(mul(poww(t[0],g[0]),mul(poww(t[1],g[1]),poww(t[2],g[2])))for g,c in x[1]if c%2)for x in f]
 Q=[values[i]for i in U[a]]
 de=1
 for i in range(6):de=mul(de,poww(t[i//2]^(i%2),e[i]))
 vlo=min(map(val,Q));assert vlo<1<<20
 for p in Q:assert val(p)>=vlo
 vals=[mul(p>>vlo,invh(de>>val(de),8))&255 for p in Q]
 W=[sum(((c>>j)&1)<<i for i,c in enumerate(vals))for j in range(8)]
 return vlo-val(de),W
def cost(pat,U):
 return sum(x.bit_count()for r in pat for x in r)
def hist(D):
 return Counter(tuple(l[1][0]for l in s)for s in D)
X=[tuple(tocoords(f,f[0][0],a,(3,1,3))for a,f in enumerate(s))for s in D[32:]]
H=hist(X)
print('heads',H)
for i,s in enumerate(X):print(i,[v for v,l in s],[l[:3]for v,l in s])
for a in range(3):
 n=[(u,[i for i,s in enumerate(X)if all((u&w).bit_count()%2==0 for w in s[a][1])])for u in range(1,256)]
 hist=Counter(len(L)for u,L in n)
 m=max(hist)
 print('axis',a,'whole arc trim histogram',hist,'best',[(u,L)for u,L in n if len(L)==m][:40])
(p/'scout_F427_core_arc_jets.json').write_text(json.dumps(X,indent=2)+'\n')
