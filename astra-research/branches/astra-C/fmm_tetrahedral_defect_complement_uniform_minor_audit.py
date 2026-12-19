"""Replay the specified Laurent-unit minor exactly from independent tensor assembly."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
p=json.loads(Path('C-FMM-155-four-cube-complement-uniform-pivots.json').read_text())
D=next(z for z in p['records'] if z['pivots_count']>=241)
piv=D['monomial_pivots'][:241]
ri={z['row']:i for i,z in enumerate(piv)}
ci={z['col']:i for i,z in enumerate(piv)}
assert len(ri)==len(ci)==241
U=np.array(base()[1][11:]).reshape(12,3,9)[:,:,:8]
Q=np.array(D['projection'],dtype=np.int64)
V=np.array([[[sum(int(v[0,l])*int(Q[i,l]) for l in range(8)) for i in range(7)],v[1].tolist(),v[2].tolist()] for v in U],dtype=object)
Z=np.zeros((7,8,8),dtype=np.int64)
for X,Y,W in V:
 for i,j,k in product(range(7),range(8),range(8)):
    Z[i,j,k]+=int(X[i])*int(Y[j])*int(W[k])
T=[Z]
for v in U[:4,1]:
 T.append(-np.einsum('i,j,k->ijk',Q@v,v,v))
E=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1)]
A=[{} for _ in ri];C=[set() for _ in ci]
I=list(combinations(range(7),3));J={u:i for i,u in enumerate(combinations(range(7),4))}
for k,(j,b) in enumerate(product(range(len(I)),range(8))):
 c=ci.get(k)
 if c is None:continue
 S=set(I[j])
 for m in set(range(7))-S:
    w=J[tuple(sorted(S|{m}))]
    s=(-1)**len(S&set(range(m)))
    for d in range(8):
        r=ri.get(8*w+d)
        if r is None:continue
        L={e:Fraction(int(s*T[k][m,b,d])) for k,e in enumerate(E) if T[k][m,b,d]}
        if L:A[r][c]=L;C[c].add(r)
coef=Fraction(1);ex=[0,0,0]
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
for k,h in enumerate(piv):
    u=tuple(h['exp']);v=Fraction(h['coefficient'])
    assert A[k][k]=={u:v},(k,A[k][k],u,v)
    coef*=v;ex=list(plus(ex,u))
    bot=C[k]-{k};top=set(A[k])-{k}
    for i in bot:
        w=A[i].pop(k)
        for j in top:
            prev=A[i].get(j,{})
            z=prev.copy()
            for alpha,x in w.items():
                for beta,y in A[k][j].items():
                    f=diff(plus(alpha,beta),u);g=z.get(f,0)-x*y/v
                    if g:z[f]=g
                    else:z.pop(f,None)
            if z:A[i][j]=z;C[j].add(i)
            elif prev:del A[i][j];C[j].remove(i)
    for j in top:C[j].remove(k)
    A[k]={};C[k]=set()
R=dict(dimension=241,projection=D['projection'],determinant_coefficient=str(coef),laurent_exponents=ex,
       row_indices=[z['row'] for z in piv],column_indices=[z['col'] for z in piv])
Path(a.out).write_text(json.dumps(R,separators=(',',':')))
print({k:v for k,v in R.items() if not k.endswith('indices')},flush=True)
