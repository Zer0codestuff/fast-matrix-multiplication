"""Transport A255 back to the exact A209/A223 coordinate system for mixed binary search."""
from pathlib import Path
import json
from verify_tensor import read,check
A=Path('../astra-A')
def apply(T,meta):
 k,r,s,a,b,c,d,e=meta;j=(k+2)%3;n=T['n']
 orig=T['uvw'[k]];dual=T['uvw'[j]]
 assert a*d-b*c==e and abs(e)==1
 c2=n[(k+1)%3];r2=n[j]
 for R in orig:
   for j0 in range(c2):
      z0,z1=r*c2+j0,s*c2+j0;x,y=R[z0],R[z1];R[z0]=a*x+b*y;R[z1]=c*x+d*y
 for R in dual:
   for i in range(r2):
      z0,z1=i*n[k]+r,i*n[k]+s;x,y=R[z0],R[z1];R[z0]=e*(d*x-c*y);R[z1]=e*(-b*x+a*y)
def inv(meta):
 k,r,s,a,b,c,d,e=meta
 return k,r,s,e*d,-e*b,-e*c,e*a,e
Q=json.loads((A/'FMM-A226-native313-eight-even-gauges.json').read_bytes())['path']
for key in ('A226-native313-eight-even-gauges','A255-native313-fixed-W-tangent-ternary'):
 p=A/f'FMM-{key}-EXACT.json'
 J=json.loads(p.read_bytes())
 for m in Q[::-1]:apply(J,inv(m))
 if key.startswith('A226'):
    K=json.loads((A/'FMM-A223-native313-nine-even-line-search-EXACT.json').read_bytes())
    assert all(J[h]==K[h]for h in 'uvw')
 else:
    f=Path('FMM-D28-A255-in-A209-coordinate-frame.json')
    f.write_text(json.dumps(J,separators=(',',':'))+'\n')
    d,T,_,_,s=read(f);L=check(d,T,'Z')
    assert L['violations']==0
    print(s,L,flush=True)
