#!/usr/bin/env python3
"""Torus Macaulay obstruction for rank-(r+1) conjugate realizations."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from hashlib import sha256
from collections import Counter
import json
# Exact eigenfield and projective coordinate charts from the sibling certificate.
exec(Path('verify_D1131_DPS48_ten_galois_projective_obstruction.py').read_text().split('Rows=')[0])
def minors(q1,q2):
    ix,A=q1;jx,B=q2;assert ix==jx
    x=[j for j in range(len(A[0]))if j not in ix]
    def lin(i,j):
        return [(j,B[i][j]),(ix[i],-A[i][j])]
    L=[]
    for i,k in combinations(range(len(A)),2):
        for j,l in combinations(x,2):
            D={}
            for s,i1,i2,j1,j2 in [(1,i,k,j,l),(-1,i,k,l,j)]:
                for (u,p),(v,q) in product(lin(i1,j1),lin(i2,j2)):
                    if p and q:
                        key=tuple(sorted((u,v)))
                        D[key]=D.get(key,F.zero)+int(s)*p*q
            D={k:v for k,v in D.items()if v}
            if D:L.append(D)
    return L
def macaulay(L,n,degree):
    cols=list(combinations_with_replacement(range(n),degree))
    ix={t:i for i,t in enumerate(cols)};R={}
    for M in combinations_with_replacement(range(n),degree-2):
        for D in L:
            W={ix[tuple(sorted(t+M))]:c for t,c in D.items()if c}
            if W:R[len(R)]=W
    Y=DomainMatrix(R,(len(R),len(cols)),F)
    W,I=Y.rref()
    for r in W.to_dok().values() if False else W.to_list():
        non=[i for i,z in enumerate(r)if z]
        if len(non)==1:return cols[non[0]],len(I)
    return None,len(I)
Rows=json.loads(Path('verify-D1128-DPS48-ten-sector-partition-final.json').read_text())['rows']
out=[]
for d in Rows:
    K=d['K']
    Q=[codet([V[k][s]for k in K])for s in range(4)]
    X=[]
    for s in range(2):
        D=minors(Q[s],Q[3-s])
        for z in [2,3]:
            m,r=macaulay(D,len(K),z)
            if m is not None:break
        X.append((m,r,z))
    out.append(dict(K=K,C_pairs_0_3_and_1_2=X))
    print(K,X,flush=True)
B0=dict(pair_targets=len(out)*2,incompatible_both=sum(all(m is not None for m,r,z in row['C_pairs_0_3_and_1_2'])for row in out),results=out)
s=json.dumps(B0,separators=(',',':'))+'\n'
Path('scout-D1135-DPS48-Galois-rank-plus-two.json').write_text(s)
print(B0['incompatible_both'],sha256(s.encode()).hexdigest())
