#!/usr/bin/env python3
"""Check that the finite-field sector rays lift the exact D1046 rational planes."""
from pathlib import Path
from itertools import product,combinations
from hashlib import sha256
import json
import numpy as np
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c+b*d
def mm(A,B):
    return [[add(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j]))for j in range(2)]for i in range(2)]
def pn(x):return (x[0]&1)|((x[1]&1)<<1)
def diag(v):return [[v,(0,0)],[(0,0),v]]
S=[[(1,0),(1,0)],[(0,-1),(-1,1)]]
A=[[(-1,1),(-1,0)],[(0,1),(1,0)]]
assert mm(S,A)==mm(A,S)==diag((-1,2))
T=[[(0,0),(-1,0)],[(1,0),(1,0)]]
assert mm(T,S)==mm(S,[[(0,1),(0,0)],[(0,0),(1,-1)]])
src=Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json')
D=json.loads(src.read_text())['all_primitive_outer_map_contents']
Y=np.array([v['integer_primitive_outer_maps']for v in D],np.int64)
G=np.array([Y[:,a].transpose(0,2,1,3).reshape(48,4,64)if a<2 else Y[:,a].transpose(0,3,1,2).reshape(48,4,64)for a in range(3)])
B=Path('D1048-planes.in')
assert np.array_equal(np.loadtxt(B,np.int64).ravel(),G.ravel())
G=G.reshape(3,48,4,16,2,2)
Ws=[];checks=0
for a in range(3):
    mode=[]
    l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
    for h in range(48):
        X=[[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U]for U in G[a,h]]
        H=[]
        for i,j in product(range(2),repeat=2):
            B0=[[M[i][j]for M in row]for row in X]
            v=next(v for v in B0 if any(pn(z)for z in v))
            p=next(j for j,z in enumerate(v)if pn(z))
            for u in B0:
                for q in range(16):
                    assert mul(v[p],u[q])==mul(u[p],v[q]),(a,h,i,j,p,q)
                    checks+=1
            H.append(sum(pn(t)<<(2*q)for q,t in enumerate(v)))
        mode.append(H)
    Ws.append(mode)
rays='\n'.join(' '.join(map(str,v))for r in Ws for v in r)+'\n'
Path('D1121-exact-lift-sector-ray-mod4.in').write_text(rays)
import sys
if len(sys.argv)>1 and sys.argv[1]=='--rays':
    print('exact sector checks',checks,'F4-ray file',sha256(rays.encode()).hexdigest())
    raise SystemExit(0)
records=[]
for s in Path('D1121-exact-lift-sector-wedge.log').read_text().splitlines():
    a,b,u,v,r,n=map(int,s.split())
    assert r==n==1128
    records.append((a,b,u,v,r))
assert {(a,b,u,v)for a,b,u,v,r in records}=={(a,b,u,v)for a,b in combinations(range(3),2)for u,v in product(range(4),repeat=2)}
O=dict(exact_original_plane_source_sha=sha256(src.read_bytes()).hexdigest(),
       integer_plane_rows_sha=sha256(Path('D1048-planes.in').read_bytes()).hexdigest(),
       exact_projected_rank_checks=checks,F4_ray_coordinates=576,F4_ray_source_sha=sha256(rays.encode()).hexdigest(),
       pair_sector_wedge_ranks=records,
       independently_pinned_modular_wedge_source_sha=sha256(Path('D1121-exact-lift-sector-wedge.log').read_bytes()).hexdigest())
s=json.dumps(O,indent=2)+'\n';Path('verify-D1121-DPS48-exact-sector-pair-rigidity.json').write_text(s)
print(sha256(s.encode()).hexdigest(),checks, len(records))
