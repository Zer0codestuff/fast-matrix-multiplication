"""Generate exact sparse 4x4 Pfaffians for tetrahedral residuals in adapted slices."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter
import numpy as np
from sympy import Matrix, ilcm
from flint import fmpz_mpoly_ctx
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--kind',choices=('pure','full'),default='pure')
P.add_argument('--pairs',choices=('basis','adapted','both'),default='both')
P.add_argument('--factor-limit',type=int,default=20000)
a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.arange(9).reshape(3,3).T.ravel()
M=list(combinations_with_replacement(range(3),3))
if a.kind=='pure':M=[(0,0,0),(1,1,1),(2,2,2),(0,1,2)]
names=[f'a{i}_{j}{k}{l}' for i in range(4) for j,k,l in M]
P0=fmpz_mpoly_ctx.get(tuple(names))
vs=P0.gens();p0=P0.from_dict({})
T=[sum(np.einsum('i,j,k->ijk',*(V[11+m][z] for z in q)) for q in set(permutations(k)))
  for m in range(4) for k in M]
B0=np.eye(9,dtype=np.int64)
XX=[]
if a.pairs in ('basis','both'):
    XX += [B0[i] for i in range(9)]+[B0[i]+B0[j] for i,j in combinations(range(9),2)]
if a.pairs in ('adapted','both'):
    D=json.loads(Path('C-FMM-102-cartan-tetrahedral-exact.json').read_text())['column_groups']
    U={j:{i:Matrix(list(map(int,u))) for i,r in enumerate(D) for k,u in r.items() if int(k)==j} for j in range(4)}
    for j in range(4):
        for i in U[j]:
            A=[U[j][i]]+[u for k in range(4) if k!=j for u in list(U[k].values())[:2]]
            M0=Matrix.hstack(*A,Matrix(np.eye(3,dtype=int).ravel().tolist())).T
            K=M0.nullspace();assert len(K)==1
            q=K[0]*ilcm(*(v.q for v in K[0]));XX.append(np.array([int(v) for v in q],dtype=np.int64))
L=[]
for x in XX:
    M1=np.einsum('i,ijk->jk',x,T0)
    MQ=np.einsum('i,nijk->njk',x,np.array(T))
    L.append([[P0.from_dict({(0,)*len(vs):int(M1[i,j])})+sum((int(MQ[k,i,j])*vs[k] for k in range(len(vs)) if MQ[k,i,j]),p0)
              for j in range(9)] for i in range(9)])
def canonical(p):
    d=p.to_dict();q=next(iter(d.values()))
    if q<0:return -p
    return p
out={};hist=Counter()
count=0
for i,j in combinations(range(len(L)),2):
    A=L[i];C=L[j]
    K={(a,b):sum((A[a][k]*C[B[k]][b]-C[a][k]*A[B[k]][b] for k in range(9)),p0)
       for a,b in combinations(range(9),2)}
    for a0,b,c,d in combinations(range(9),4):
        f=K[a0,b]*K[c,d]-K[a0,c]*K[b,d]+K[a0,d]*K[b,c]
        if not f:continue
        dic=f.to_dict();deg=int(max(map(sum,dic)))
        hist[(deg,len(dic))]+=1
        if deg<=2 or len(dic)<=9 or count<a.factor_limit:
            fs=canonical(f);key=str(fs)
            if key not in out:out[key]=dict(x=XX[i].tolist(),y=XX[j].tolist(),pfaffian=[a0,b,c,d],degree=deg,
                                       monomials=len(dic),factorization=[(str(g),int(e)) for g,e in fs.factor()[1]] if deg<=2 else [])
        count+=1
    if i+1==j and i%8==0:print('pairs through',i, 'unique',len(out),flush=True)
Y=dict(kind=a.kind,names=names,pairs=a.pairs,slices=len(L),nonzero=count,histogram_sorted=[(k,v) for k,v in sorted(hist.items())],
       equations=[dict(poly=k,**v) for k,v in out.items()])
Path(a.out).write_text(json.dumps(Y,separators=(',',':')))
print('total',count,'unique',len(out),'degree<=2',sum(v['degree']<=2 for v in out.values()),flush=True)
