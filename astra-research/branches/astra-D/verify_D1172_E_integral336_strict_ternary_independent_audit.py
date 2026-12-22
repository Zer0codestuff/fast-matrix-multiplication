#!/usr/bin/env python3
"""Independent dense GEMM replay of E's strict ternary integral D1047 rebase."""
from pathlib import Path
from hashlib import sha256
from itertools import product
import gzip,json
import numpy as np
x=Path('../astra-E/integral336-ternary/8x8x8-r336-ZT-rebased.json.gz')
y=Path('verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json')
H=lambda p:sha256(p.read_bytes()).hexdigest()
M=json.loads(gzip.decompress(x.read_bytes()));B=json.loads(y.read_bytes())
assert H(x)=='d4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a'
assert M['source_sha']==H(y)
T=np.array(M['term_factors'],np.int64).reshape(336,3,8,8)
U=np.array(B['term_factors'],np.int64).reshape(336,3,8,8)
assert set(T.ravel())=={-1,0,1} and np.all(np.any(T,axis=(2,3)))
G=np.array(M['matrices'],dtype=object)
J=np.array(M['inverses'],dtype=object);I=np.eye(8,dtype=object)
assert G.shape==J.shape==(3,8,8) and np.all(G@J==I)and np.all(J@G==I)
Q=[G[0]@U[:,0].astype(object)@J[1],G[1]@U[:,1].astype(object)@J[2],J[0].T@U[:,2].astype(object)@G[2].T]
assert all(np.array_equal(Q[a],T[:,a])for a in range(3))
E=np.zeros((4096,64),np.int64)
for i,j,k in product(range(8),repeat=3):
 E[(8*i+j)*64+8*j+k,8*i+k]=1
D=[]
for A in [U,T]:
 A0,A1,C=A.reshape(336,3,64).transpose(1,0,2)
 lim=sum(int(np.max(abs(a)))*int(np.max(abs(b)))*int(np.max(abs(c)))for a,b,c in zip(A0,A1,C))
 assert lim<2**62
 X=(A0[:,:,None]*A1[:,None,:]).reshape(336,4096)
 R=X.T@C
 assert np.array_equal(R,E)
 D.append(lim)
O=dict(target_sha=H(x),source_sha=H(y),all336_nonzero=True,
       coefficient_set=[-1,0,1],termwise_gauge_coefficient_checks=336*3*64,
       exact_Brent_equations_each=int(E.size),zero_residual_for_both=True,dense_no_wrap_bounds=D,
       abs_max_source=int(abs(U).max()),coefficient_nonzeros_by_leg=list(map(int,np.count_nonzero(T,axis=(0,2,3)))))
s=json.dumps(O,indent=2)+'\n';Path('verify-D1172-E-integral336-strict-ternary-independent-audit.json').write_text(s)
print(s,sha256(s.encode()).hexdigest())
