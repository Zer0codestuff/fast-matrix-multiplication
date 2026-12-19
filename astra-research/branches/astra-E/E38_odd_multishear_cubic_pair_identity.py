"""Two exact elementary pair dependencies on every triple of sheared vertices."""
from pathlib import Path
from itertools import permutations,product
from collections import defaultdict,Counter
from fractions import Fraction as F
import json
from sympy import Matrix
from E37_odd_shear_symbolic import U
p=Path(__file__).resolve().parent
dirs=tuple(permutations(range(3),2))
def fadd(A,B):
    C=defaultdict(int,A)
    for k,c in B.items():C[k]+=c
    return Form({k:c for k,c in C.items() if c})
class Form(dict):
    def __add__(a,b):return fadd(a,b)
    def __radd__(a,b):return a if b==0 else fadd(b,a)
    def __sub__(a,b):return fadd(a,-b)
    def __neg__(a):return Form({k:-c for k,c in a.items()})
    def __mul__(a,c):return Form({k:c*v for k,v in a.items() if c*v})
    __rmul__=__mul__
class View:
    def __init__(self,j,cut=(0,1,2)):self.j=j;self.cut=cut
    def entry(self,b,i,j):
        e=dirs.index((i,j))
        if self.j==1:return Form({4*e+b:1})
        return Form({4*e+(b//2 if j in self.cut else b):(-1 if j in self.cut and b%2 else 1)})
def parts(g,cut=(0,1,2)):
    k,V,s=g;B=View(1);C=View(2,cut)
    if k=='cube':return U._cycle(B,*V,s),(-1 if s else 1)*U._cycle(C,*V,s)
    if k=='tri':return U._mixed(B,V[2],V[0],V[1],s),(-1 if s else 1)*U._mixed(C,V[1],V[2],V[0],s)
    i,j=V;assert k=='edge'
    if s==2:return -B.entry(2,i,j)-B.entry(3,i,j),C.entry(1,i,j)+C.entry(3,i,j)
    if s==7:return B.entry(0,i,j)+B.entry(1,i,j),C.entry(0,i,j)+C.entry(2,i,j)
    raise ValueError(g)
def solve(V):
    rot=[V[i:]+V[:i] for i in range(3)];tags=[('cube',V,s) for s in (0,1)]+[('tri',W,s) for W,s in product(rot,(0,1))]+[('edge',W[:2],s) for W,s in product(rot,(2,7))]
    D=[]
    for g in tags:
        a,b=parts(g);d={i*24+j:u*v for (i,u),(j,v) in product(a.items(),b.items())};D.append(d)
    R=sorted(set().union(*D));A=Matrix([[P.get(i,0) for P in D] for i in R]);N=A.nullspace();assert len(N)==1
    v=list(N[0]);i=next(i for i,g in enumerate(tags) if g==('tri',rot[-1],1));assert v[i];v=[x/v[i] for x in v];assert all(x and x.q==1 for x in v);assert A*Matrix(v)==Matrix.zeros(len(R),1)
    return dict(orientation=V,pivot=tags[i],rank=A.rank(),rows=len(R),terms=[[g,int(x)] for g,x in zip(tags,v)])
if __name__=='__main__':
    A=[solve(V) for V in ((0,1,2),(0,2,1))]
    (p/'E38-odd-multishear-cubic-pair-identity.json').write_text(json.dumps(A,indent=2)+'\n')
    print(A,flush=True)
