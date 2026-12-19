"""Look for Strassen certificates forcing the whole exceptional two-slice pencil singular."""
import argparse,json
from itertools import combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--parameter',default='1');P.add_argument('--prime',type=int,default=65521)
P.add_argument('--multipliers',type=int,default=0);a=P.parse_args();p=a.prime
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())['0']
S=[Matrix([[sympify(z) for z in row] for row in r]) for r in q['slices']]
q2=json.loads(Path('C-FMM-165-seven-cube-fixed-pencils.json').read_text())['0']
M0,M1=[Matrix([[sympify(z) for z in row] for row in r]) for r in q2['directions']]
h=sympify(a.parameter);B=M0+h*M1
R=B.adjugate(method='domain-ge').applyfunc(expand)
V=tuple(map(sympify,q['parameters']))+((h,) if h.free_symbols else ())
target=Poly(B.det(method='domain-ge'),*V,domain=QQ)
G=[];P0=[]
for i,j in combinations(range(7),2):
    K=(S[i]*R*S[j]-S[j]*R*S[i]).applyfunc(expand)
    for k,l in combinations(range(7),2):
        f=K[k,l]
        if f:
            for d in range(a.multipliers+1):
                G.append(Poly(f*h**d,*V,domain=QQ));P0.append((i,j,k,l,d))
print('polys',len(G),'max degree',max(f.total_degree() for f in G),flush=True)
rows=[dict(f.terms()) for f in G]+[dict(target.terms())]
mons=sorted(set().union(*(set(f.keys()) for f in rows)),key=lambda x:(sum(x),x),reverse=True)
index={m:i for i,m in enumerate(mons)}
D=np.zeros((len(rows),len(mons)),dtype=np.int64)
for j,f in enumerate(rows):
 for m,v in f.items():D[j,index[m]]=(int(v.p)*pow(int(v.q),-1,p))%p
W={};selected=[]
for i,row in enumerate(D[:-1]):
    R=row.copy()
    for j,S in W.items():R=(R-R[j]*S)%p
    Q=np.flatnonzero(R)
    if len(Q):
        j=int(Q[0]);W[j]=R*pow(int(R[j]),-1,p)%p;selected.append(i)
R=D[-1].copy()
for j,S in W.items():R=(R-R[j]*S)%p
outside=bool(np.any(R))
out=dict(prime=p,parameter=a.parameter,coefficient_rank=len(W),monomials=len(mons),outside_mod_prime=outside)
print(out,flush=True)
if not outside:
    K=Matrix([[rows[i].get(mons[j],0) for i in selected] for j in W])
    rhs=Matrix([rows[-1].get(mons[j],0) for j in W])
    z=K.inv()*rhs
    R=Poly(0,*V,domain=QQ)
    for j,c in zip(selected,z):
        if c:R+=G[j]*c
    if R==target:
        out['exact_combination']=[(P0[i],str(c)) for i,c in zip(selected,z) if c]
        out['determinant']=str(factor(target.as_expr()))
        print('exact combination terms',len(out['exact_combination']),flush=True)
Path(a.out).write_text(json.dumps(out,indent=2))
