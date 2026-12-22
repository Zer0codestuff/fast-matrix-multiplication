import json
from itertools import product
from pathlib import Path
p=Path(__file__).parent
d=p.parent.parent/'astra-D'/'scout-D964-DPS48-binary-orbit-search-input.json'
D=json.loads(d.read_text())
T=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
S={(i,j,k) for i in range(8)for j in range(8)for k in range(8)if T[i][j]>>k&1}
assert S==set(map(tuple,D['binary_target']))
acts=[]
perms=set()
for perm,X in D['actions']:
 if perm in ([1,2,0],[2,0,1]) and tuple(perm) in perms:continue
 if perm[0]!=0 and perm not in ([1,2,0],[2,0,1]):continue
 assert all(sorted(M)==list(range(256)) and not M[0] and all(M[x]==M[x^(x&-x)]^M[x&-x] for x in range(1,256)) for M in X)
 Q=set()
 pinv=[perm.index(j) for j in range(3)]
 for u in S:
  A=[[k for k in range(8)if X[a][1<<u[a]]>>k&1]for a in range(3)]
  for x in product(*A):Q.symmetric_difference_update([tuple(x[j]for j in pinv)])
 assert Q==S
 perms.add(tuple(perm))
 if perm[0]==0:acts.append(X[0])
assert {(1,2,0),(2,0,1)}<=perms
R=[min(q[x]for q in acts)for x in range(256)]
assert all(R[q[x]]==R[x]for q in acts for x in range(256))
print('exact mode0 stabilizer actions',len(acts),'orbits',sorted(set(R)-{0}))
(p/'orbits_0.txt').write_text(' '.join(map(str,R))+'\n')
for v0 in [17,22]:
 a2=[q for q in acts if q[v0]==v0]
 R2=[min(q[x]for q in a2)for x in range(256)]
 assert all(R2[q[x]]==R2[x]for q in a2 for x in range(256))
 print(v0,'stabilizer',len(a2),'orbits',len(set(R2)-{0,v0}))
 (p/f'orbits_0_after_{v0}.txt').write_text(' '.join(map(str,R2))+'\n')
