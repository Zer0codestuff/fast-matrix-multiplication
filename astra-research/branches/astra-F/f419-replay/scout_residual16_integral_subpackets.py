from pathlib import Path
from fractions import Fraction
from itertools import product
from collections import defaultdict, Counter
import json,numpy as np
P=Path(__file__).parent
scope={'__file__':str(P/'scout_scaled_vertex_lattices_2adic_depth1.py')}
src=(P/'scout_scaled_vertex_lattices_2adic_depth1.py').read_text()
exec(src[:src.index('grand=')],scope)
Z=scope['Z'];val=scope['val']
def go(q):
 L=[[val(m,tuple(map(Fraction,q)))for m in z]for z in Z[32:]]
 e=max(sum(p for A,p in r)for r in L)
 from math import gcd
 T=np.array([np.einsum('i,j,k->ijk',*(a.reshape(-1)for a,k in W)).reshape(-1)*(1<<(e-sum(p for A,p in W)))for W in L],dtype=np.int64)
 g=0
 for a in T:
    g=gcd(g,int(np.gcd.reduce(np.abs(a))))
 d=math.gcd(g,1<<e) if False else gcd(g,1<<e)
 T=T//d;N=(1<<e)//d
 assert N==4
 V=T%N
 D=defaultdict(list)
 x=np.zeros(V.shape[1],dtype=np.uint8)
 def basis(bits):
    R=np.array([(bits>>i)&1 for i in range(8)],dtype=np.int64)
    return R
 for i in range(256):
    r=(basis(i)@V[:8]%N).astype(np.uint8)
    D[r.tobytes()].append(i)
 S=[]
 for j in range(256):
    r=(-basis(j)@V[8:]%N).astype(np.uint8)
    for i in D[r.tobytes()]:S.append(i+256*j)
 S.sort(key=lambda i:i.bit_count())
 mins=[]
 for i in S:
    if i and not any(i&j==j for j in mins):mins.append(i)
 return {'all_integral_subpackets':dict(Counter(i.bit_count()for i in S)),
         'inclusion_minimal_integral_subpackets':[[j+32 for j in range(16)if (i>>j)&1]for i in mins]}
out={str(q):go(q)for q in ((-1,-1,-1),(-1,1,-1))}
print(json.dumps(out,indent=2))
(P/'residual16_integral_subpacket_census.json').write_text(json.dumps(out,indent=2)+'\n')

