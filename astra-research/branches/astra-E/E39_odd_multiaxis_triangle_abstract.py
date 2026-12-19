"""Pure all-cut triangle under two-axis row and column restrictions."""
from pathlib import Path
from itertools import permutations,product
from collections import Counter
from fractions import Fraction as F
import json
from sympy import Matrix
from E38_odd_multishear_cubic_pair_identity import Form,U,dirs
from edge_pair_collision_beam_open import canonical,delta,merge
p=Path(__file__).resolve().parent
class View:
    def __init__(self,j,mask):self.j=j;self.mask=mask
    def entry(self,b,i,j):
        a,c=divmod(b,2);r=self.j in self.mask;h=(self.j+1)%3 in self.mask or (r and a and self.j in (0,2))
        e=dirs.index((i,j));z=j if r and a else e
        return Form({12*(b//2)+2*z+(0 if h else c):(-1 if h and c else 1)})
def parts(g,mask):
    k,V,s=g;A,B,C=(View(j,mask) for j in range(3))
    if k=='cube':return U._cycle(A,*V,s),U._cycle(B,*V,s),(-1 if s else 1)*U._cycle(C,*V,s)
    if k=='tri':return U._mixed_factors((A,B,C),*V,s)
    raise ValueError(g)
def steps(mask):
    tags=[('cube',(0,1,2),s) for s in (0,1)]+[('cube',(0,2,1),s) for s in (0,1)]+[('tri',V,s) for V,s in product(permutations(range(3)),(0,1))]
    H=[parts(g,mask) for g in tags];R=[];T=canonical((F(1),*(tuple(P.get(i,0) for i in range(24)) for P in Q)) for Q in H);Z=T
    while (W:=merge(Z)) is not None:assert not delta(T,W);Z=W
    cols=[];dims=[]
    for j in range(3):
        D=[];u,v=(j+1)%3,(j+2)%3
        for A in H:D.append({i*24+k:p*q for (i,p),(k,q) in product(A[u].items(),A[v].items())})
        I=sorted(set().union(*D));A=Matrix([[C.get(i,0) for C in D] for i in I]);N=A.nullspace()
        cols.append(dict(mode=j,rows=len(I),nullity=len(N),support=[sum(bool(c) for c in r) for r in N]))
        X=Matrix([[q[j].get(i,0) for i in range(24)] for q in H]);dims.append(X.rank())
    return dict(mask=mask,initial_nonzero=len(T),after_pair_merges=len(Z),spans=dims,pair_kernels=cols)
if __name__=='__main__':
    Q=[steps(M) for M in ((),(0,),(0,1),(0,1,2))]
    (p/'E39-odd-multiaxis-triangle-abstract.json').write_text(json.dumps(Q,indent=2)+'\n');print(Q,flush=True)
