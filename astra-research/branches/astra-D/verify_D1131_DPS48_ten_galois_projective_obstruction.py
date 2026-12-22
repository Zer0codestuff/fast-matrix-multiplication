#!/usr/bin/env python3
"""Exploit conjugation on the 24 LP-deficient ten-leaf supports over Q."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from sympy import QQ, Poly, symbols
from sympy.polys.matrices import DomainMatrix
import json
# Reuse only elementary installed exact source arithmetic.
src=Path('verify_D1121_DPS48_exact_sector_pair_rigidity.py').read_text().split('Ws=[]')[0]
exec(src)
x=symbols('x')
F=QQ.alg_field_from_poly(Poly(x*x-x+1,x))
e=F.unit
def rf(P):
    return DomainMatrix(P,(len(P),len(P[0])),F).rref()[1]
def matrix(P):
    return DomainMatrix(P,(len(P),len(P[0])),F)
def one(X):
    return F.convert(X[0])+F.convert(X[1])*e
V=[]
for h in range(48):
    X=[[mm(mm(A,[[(int(z),0)for z in row]for row in M]),S)for M in U]for U in G[2,h]]
    H=[]
    for i,j in product(range(2),repeat=2):
        B0=[[M[i][j]for M in row]for row in X]
        v=next(v for v in B0 if any(pn(z)for z in v))
        H.append([one(z)for z in v])
    V.append(H)
def codet(X):
    ind=list(rf([list(t)for t in zip(*X)]))
    assert len(ind)==7
    p=list(rf([X[k]for k in ind]))
    assert len(p)==7
    A=matrix([[X[k][j]for k in ind]for j in p]).inv()
    Y=A.matmul(matrix([[X[k][j]for k in range(len(X))]for j in p])).to_list()
    # Check every one of the source coordinates, not only pivots.
    assert matrix([X[k]for k in ind]).transpose().matmul(matrix(Y)).to_list()==[list(t)for t in zip(*X)]
    return ind,Y
def strq(f):return str(F.to_sympy(f))
def cyclic_ratio(q1,q2):
    ix,A=q1;jx,B=q2
    assert ix==jx
    D={}
    for i,j in product(range(len(A)),range(len(A[0]))):
        a,b=A[i][j],B[i][j]
        if bool(a)!=bool(b):return False,dict(zero_support=(i,j,strq(a),strq(b)))
        if a:D[i,j]=b/a
    O={}
    while len(O)<len(A)+len(A[0]):
        edge=next(((i,j)for i,j in D if ('r',i)in O and ('c',j)not in O or ('r',i)not in O and ('c',j)in O),None)
        if edge:
            i,j=edge;a=('r',i);b=('c',j)
            if a in O:O[b]=O[a]/D[i,j]
            else:O[a]=O[b]*D[i,j]
        else:
            left=[('r',i)for i in range(len(A))]+[('c',j)for j in range(len(A[0]))]
            k=next(q for q in left if q not in O)
            O[k]=F.one
    for (i,j),v in D.items():
        w=O['r',i]/O['c',j]
        if v!=w:return False,dict(cycle_last_edge=(i,j),ratio=strq(v),tree_implied=strq(w),
                                   tree_labels=[(d,i,strq(q))for (d,i),q in O.items()])
    return True,None
Rows=json.loads(Path('verify-D1128-DPS48-ten-sector-partition-final.json').read_text())['rows']
out=[]
for d in Rows:
    K=d['K']
    Q=[codet([V[k][s]for k in K])for s in range(4)]
    V0=[cyclic_ratio(Q[s],Q[3-s])for s in range(2)]
    out.append(dict(K=K,C_pairs_0_3_and_1_2=V0))
    print(K,[z for z,_ in V0],flush=True)
B0=dict(pair_targets=len(out)*2,incompatible_both=sum(not any(z for z,d in row['C_pairs_0_3_and_1_2'])for row in out),results=out)
s=json.dumps(B0,separators=(',',':'))+'\n'
Path('verify-D1131-DPS48-ten-galois-projective-obstruction.json').write_text(s)
print(B0['incompatible_both'],sha256(s.encode()).hexdigest())
