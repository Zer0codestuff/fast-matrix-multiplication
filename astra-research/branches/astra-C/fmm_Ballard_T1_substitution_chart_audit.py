"""Independent exact replay of the constant quotient minor proving R(T1)=11."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
raw=json.loads(Path('C-FMM-194-T1-Koszul-substitution-constant-charts.json').read_text())
k=2;rec=raw['pivot_records'][str(k)];assert len(rec)==181
D=Matrix(raw['basis']);ids=D.T.rref()[1]
L=D[list(ids),:].inv()*Matrix.eye(9)[list(ids),:];assert L*D==Matrix.eye(8)
F,U=seed()
terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1)]+[np.roll(U[:3],q,axis=1) for q in range(3)])
Q=[]
for M in terms:
    V=[]
    for f in M:
        w=L*Matrix(f.tolist());assert D*w==Matrix(f.tolist()) and all(z.q==1 for z in w)
        V.append([int(z) for z in w])
    Q.append(V)
T=np.zeros((8,8,8),dtype=np.int64)
for X,Y,W in Q:
 for i,j,h in product(range(8),repeat=3):
    T[i,j,h]+=X[i]*Y[j]*W[h]
ri={i:n for n,(i,j,v) in enumerate(rec)};ci={j:n for n,(i,j,v) in enumerate(rec)}
assert len(ri)==len(ci)==181
A=[{} for _ in ri];C=[set() for _ in ci]
I=list(combinations(range(7),3));J={u:i for i,u in enumerate(combinations(range(7),4))}
V=[j for j in range(8) if j!=k]
Z=(0,)*7
for i in range(280):
 j,b=divmod(i,8)
 c=ci.get(i)
 if c is None:continue
 S=set(I[j])
 for m in set(range(7))-S:
    w=J[tuple(sorted(S|{m}))]
    s=(-1)**len(S&set(range(m)))
    e=tuple(int(j==m) for j in range(7))
    for d in range(8):
        r=ri.get(8*w+d)
        if r is None:continue
        L0={}
        if T[V[m],b,d]:L0[Z]=Fraction(int(s*T[V[m],b,d]))
        if T[k,b,d]:L0[e]=Fraction(int(-s*T[k,b,d]))
        if L0:A[r][c]=L0;C[c].add(r)
coef=Fraction(1)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
for k,(_,_,v) in enumerate(rec):
    v=Fraction(v)
    assert A[k][k]=={Z:v},(k,A[k][k],v)
    coef*=v
    bot=C[k]-{k};top=set(A[k])-{k}
    for i in bot:
        w=A[i].pop(k)
        for j in top:
            prev=A[i].get(j,{})
            z=prev.copy()
            for alpha,x in w.items():
                for beta,y in A[k][j].items():
                    f=plus(alpha,beta);g=z.get(f,0)-x*y/v
                    if g:z[f]=g
                    else:z.pop(f,None)
            if z:A[i][j]=z;C[j].add(i)
            elif prev:del A[i][j];C[j].remove(i)
    for j in top:C[j].remove(k)
    A[k]={};C[k]=set()
R=dict(dimension=181,projection_chart_coordinate=2,basis=D.tolist(),constant_minor=str(coef),
       row_indices=[i for i,j,z in rec],column_indices=[j for i,j,z in rec])
Path(a.out).write_text(json.dumps(R,separators=(',',':'),default=str))
print({k:v for k,v in R.items() if not k.endswith('indices') and k!='basis'},flush=True)
