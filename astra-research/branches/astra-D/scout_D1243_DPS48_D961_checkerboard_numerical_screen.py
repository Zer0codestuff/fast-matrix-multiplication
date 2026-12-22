#!/usr/bin/env python3
"""Find F507-style eight-strip structure at the exceptional numerical CP16 chart."""
import numpy as np
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction
import json
from hashlib import sha256
D=json.loads(Path('scout-D1227-DPS48-boundary-involution-blocks.json').read_text())
T=np.array([[[float(Fraction(t))for t in r]for r in p]for p in D['target']])
P=Path('scout-D1228-r16-group0-seed0-cx0.npz')
X=np.load(P)
U=[X[f'arr_{a}']for a in range(3)]
def plane(V,J):
 Q=np.zeros((8,8))
 for j,i in enumerate(J):
   Q[:4,2*j]=V[:4,i];Q[4:,2*j+1]=V[4:,i]
 return Q
parts=[set(J)for J in combinations(range(4),2)]
cohorts=[]
for a,b in [(0,1),(0,2),(1,2)]:
 c=next(i for i in range(3)if i!=a and i!=b)
 for I in combinations(range(8),4):
    J=[i for i in range(8)if i not in I]
    W=plane(U[a],I);Z=plane(U[b],J)
    if abs(np.linalg.det(W))*abs(np.linalg.det(Z))<1e-10:continue
    M=np.transpose(T,[a,b,c])
    M=(np.linalg.inv(W)@M.reshape(8,64)).reshape(8,8,8)
    M=(np.linalg.inv(Z)@np.moveaxis(M,1,0).reshape(8,64)).reshape(8,8,8).transpose(1,0,2)
    mm=np.linalg.norm(M)
    for ip,jp in product(parts,repeat=2):
       H=[]
       for x in range(4):
          y=[i for i in range(4)if (x in ip)!=(i in jp)]
          H.append(M[2*x:2*x+2][:,[2*i+j for i in y for j in range(2)]])
       for y in range(4):
          x=[i for i in range(4)if (i in ip)==(y in jp)]
          H.append(M[[2*i+j for i in x for j in range(2)],2*y:2*y+2].transpose(1,0,2))
       scores=[]
       for R in H:
          s=[np.linalg.svd(np.moveaxis(R,k,0).reshape(R.shape[k],-1),compute_uv=False)for k in (1,2)]
          scores.append(float(max(t[2]for t in s))/mm)
       cohorts.append([max(scores),a,b,list(I),J,sorted(ip),sorted(jp),scores])
cohorts.sort()
print(len(cohorts),'candidates; best',cohorts[:8])
p=Path('scout-D1243-DPS48-D961-checkerboard-numerical-screen.json')
s=json.dumps(cohorts[:200],indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest())
