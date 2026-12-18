"""Finite projective census of tangent and secant supports at the B contraction."""
from pathlib import Path
from itertools import product
from collections import Counter
import contextlib,io,json
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
 import packet_18_dual_envelope as D
from packet_six_tangent_rank import projective,echelon

def mat(V):return np.asarray(V,dtype=np.int64)%3
P=D.P;d1,d2=D.S[2],D.S[0]
U=mat(D.E)
T1=tuple(T[0] for T in D.L0.values())
W=P.basis(T1);assert len(W)==6 and len(U)==7
L=Counter();K=[]
for t in projective(7):
    G=mat(t)@U%3
    r=len(echelon(G.reshape(d1,d2)))
    L[r]+=1
    if r<=2:K.append(G)
Tangent=[]
for G,a,c in D.L0.values():
    Z=P.basis([*(np.outer(c,x).ravel() for x in np.eye(d2,dtype=np.int64)),*(np.outer(y,a).ravel() for y in np.eye(d1,dtype=np.int64))])
    Tan=7-len(echelon([P.quotient(u,Z) for u in U]))
    Tangent.append(Tan)
print(D.S,d1,d2,len(T1),L,'rank<=2 span',len(echelon(K)), 'tangent',Tangent,flush=True)
Path('packet_18_higher_pole_support_result.json').write_text(json.dumps(dict(shape=D.S,B_pair_rank_hist=dict(L),
    rank_le2_len=len(echelon(K)),rank1_tangent_dims=Tangent),indent=2)+'\n')
