"""Sparse exact Strassen equations on exceptional paired-split seven-cube charts."""
import argparse,json
from itertools import combinations,product
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0)
P.add_argument('--slices',default='central');P.add_argument('--prime',type=int,default=65521)
a=P.parse_args();p=a.prime
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())[str(a.chart)]
S=[Matrix([[sympify(z) for z in row] for row in r]) for r in q['slices']]
B=Matrix([[sympify(z) for z in row] for row in q['B_reg']])
if a.slices!='central':
    z=[int(x) for x in a.slices.split(',')]
    B=sum((x*M for x,M in zip(z,S)),Matrix.zeros(7))
R=B.adjugate(method='domain-ge').applyfunc(expand)
V=tuple(map(sympify,q['parameters']))
G=[];P0=[]
for i,j in combinations(range(7),2):
    K=(S[i]*R*S[j]-S[j]*R*S[i]).applyfunc(expand)
    for k,l in combinations(range(7),2):
        f=K[k,l]
        if f:
            G.append(Poly(f,*V,domain=QQ));P0.append((i,j,k,l))
print('polys',len(G),'max degree',max(f.total_degree() for f in G),flush=True)
mons=sorted(set().union(*(set(f.monoms()) for f in G)),key=lambda x:(sum(x),x),reverse=True)
rows=[dict(f.terms()) for f in G];index={m:i for i,m in enumerate(mons)}
D=np.zeros((len(G),len(mons)),dtype=np.int64)
for j,f in enumerate(rows):
 for m,v in f.items():D[j,index[m]]=(int(v.p)*pow(int(v.q),-1,p))%p
W={};selected=[]
for i,row in enumerate(D):
    R=row.copy()
    for j,S in W.items():R=(R-R[j]*S)%p
    Q=np.flatnonzero(R)
    if len(Q):
        j=int(Q[0]);W[j]=R*pow(int(R[j]),-1,p)%p;selected.append(i)
print('coefficient rank',len(W),'monomials',len(mons),'lowest-pivot-degree',min(sum(mons[j]) for j in W),flush=True)
# Extract all low-degree consequences by an exact kernel against higher-degree components.
low={}
for d in range(0,3):
    K=[i for i,m in enumerate(mons) if sum(m)>d]
    mK=Matrix([[f.get(mons[i],0) for i in K] for f in rows])
    N=mK.T.nullspace()
    Q=[]
    for z in N:
        f=expand(sum((c*e.as_expr() for c,e in zip(z,G) if c),0))
        if f and f not in Q:Q.append(f)
    low[str(d)]=[str(factor(x)) for x in Q]
    print('degree',d,'count',len(Q),[str(factor(f)) for f in Q[:10]],flush=True)
    if d==0 and Q:break
out=dict(chart=a.chart,slice=a.slices,commutators=P0,polynomials=[str(factor(f.as_expr())) for f in G],
         degree_consequences=low,rank_mod_prime=len(W),prime=p,monomials=len(mons))
Path(a.out).write_text(json.dumps(out,separators=(',',':')))
