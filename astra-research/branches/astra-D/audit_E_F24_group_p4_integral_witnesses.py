"""Independent exact preimage replay of all 666 E/Q grouped profiles as GL4(Z)."""
from collections import Counter
from itertools import product
import json,sys,hashlib,time
import numpy as np
from sympy import Matrix
from audit_E_F03_common_factor import E,D,extract
J=json.loads((E/'F24-GROUPED-P4-FULL-FLAGS.json').read_text());Q=tuple(J['base']);O,s=extract(J['outer'],Q);Z=[];R=Counter()
M=[np.array([[[A.get((i,k),0)for k in range(Q[(j+1)%3])]for i in range(Q[j])]for A in (U[j]for U in O)],dtype=np.int64)for j in range(3)]
P=[];t=time.time()
for j,x in enumerate(J['profiles']):
 G=Matrix(x['gauge']);d=int(G.det());V=G.inv();assert abs(d)==1 and all(v.q==1 for A in (G,V)for v in A)
 H=[np.array(z.tolist(),dtype=np.int64)for z in (G,V)];limit=4*max(np.abs(z).max()for z in H)*max(np.abs(z).max()for z in M)
 assert limit<1<<63
 B=M[0]@H[0];C=H[1]@M[1];W=[]
 for r in range(1,4):
    m=sum(1<<i for i in range(len(O))if not np.any(B[i,:,:r])or not np.any(C[i,:r,:]));W.append(m)
 assert W==x['term_masks']
 f=[min(sum(bool(m&(1<<i))for m in W)for i in g)for g in J['groups']];assert f==x['first'];P.append(tuple(f));R[d]+=1
assert len(P)==len(set(P))==666
H=dict(source=J['outer'],witnessed_profiles=len(P),integer_determinants=dict(R),all_term_masks_reproduced=666,all_group_masks_reproduced=666,proof='each member of the complete GL4(Q) grouped maximal profile atlas has an explicit GL4(Z) realization; every coordinate and grouped release mask independently replayed, so exact grouped Pareto frontier is identical over Q and Z',input_profile_matrix_sha=hashlib.sha256((E/'F24-GROUPED-P4-FULL-FLAGS.json').read_bytes()).hexdigest(),seconds=time.time()-t)
(D/'audit_E_F24_group_p4_integral_witnesses_result.json').write_text(json.dumps(H,indent=2)+'\n');print(H,flush=True)
