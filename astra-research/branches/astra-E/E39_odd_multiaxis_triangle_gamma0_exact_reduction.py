"""Enumerate exact pure-triangle pair eliminations under multi-axis shear."""
from pathlib import Path
from itertools import product,permutations
from collections import defaultdict
from fractions import Fraction as F
from time import perf_counter
import sys,json
from sympy import Matrix
from E39_odd_multiaxis_triangle_abstract import U,Form,dirs
from edge_pair_collision_beam_open import norm,delta,canonical
p=Path(__file__).resolve().parent
U._sum=lambda A:sum(A,Form())

class View:
 def __init__(self,j,mask):self.j=j;self.mask=mask
 def entry(self,b,i,j):
    a,c=divmod(b,2);r=self.j in self.mask;h=(self.j+1)%3 in self.mask;e=dirs.index((i,j))
    # Axes 0/1 start from E35's two X cuts, hence star closure on modes A and C.
    if r and a and self.j==0:return Form()

    if r and a and self.j in (0,2):return Form({24:(1 if c else -1)})
    z=j if r and a else e
    return Form({12*a+2*z+(0 if h else c):(-1 if h and c else 1)})
def parts(g,mask):
 k,V,s=g;A,B,C=(View(j,mask) for j in range(3))
 if k=='cube':return U._cycle(A,*V,s),U._cycle(B,*V,s),(-1 if s else 1)*U._cycle(C,*V,s)
 if k=='tri':return U._mixed_factors((A,B,C),*V,s)
 raise ValueError(g)
def pair(T,j):
 X=[];u,v=(j+1)%3,(j+2)%3
 for w,*A in T:X.append({i*25+k:a*b for i,a in enumerate(A[u]) if a for k,b in enumerate(A[v]) if b})
 I=sorted(set().union(*X));B=Matrix([[C.get(i,0) for C in X] for i in I])
 return B.nullspace()
def reduce(T,j,i,L):
 h=T[i][0]/F(L[i]);ans=[]
 for w,*A in T:
    k=len(ans)
    ans.append((w,*A))
 pivot=T[i][j+1];R=[]
 for k,(w,*A) in enumerate(T):
    if k==i:continue
    a=F(L[k])
    if a:A[j]=tuple(w*x-a*h*y for x,y in zip(A[j],pivot));w=F(1)
    R.append((w,*A))
 return canonical(R)
def run(mask,limit):
 V=[('cube',(0,1,2),s) for s in (0,1)]+[('cube',(0,2,1),s) for s in (0,1)]+[('tri',W,s) for W,s in product(permutations(range(3)),(0,1))]
 T=canonical((F(1),*(tuple(P.get(i,0) for i in range(25)) for P in parts(g,mask))) for g in V);Z={T:[]};B=T;path=[];t0=perf_counter();records=[]
 for k in range(8):
    H={};count=0
    for A,x in Z.items():
        for j in range(3):
            for R in pair(A,j):
                for i,z in enumerate(R):
                    if z:
                        N=reduce(A,j,i,R)
                        if N in H:continue
                        H[N]=[*x,(j,i,tuple(str(a) for a in R))];count+=1
                        if len(N)<len(B):
                            B=N;path=H[N];assert not delta(T,B);print('new',len(B),path,'sec',round(perf_counter()-t0,1),flush=True)
        if len(H)>limit*3:break
    records.append(dict(step=k+1,proposals=count));Z=dict(sorted(H.items(),key=lambda X:(len(X[0]),sum(sum(x!=0 for y in t[1:] for x in y) for t in X[0])))[:limit]);print('depth',k+1,'proposed',count,flush=True)
    if not Z:break
 (p/('E39-odd-multiaxis-triangle-gamma0-exact-'+''.join(map(str,mask))+'.json')).write_text(json.dumps(dict(mask=mask,rank_upper=len(B),steps=path,records=records,terms=[[str(w),*X] for w,*X in B]),indent=2)+'\n')
if __name__=='__main__':run(tuple(map(int,sys.argv[1])),int(sys.argv[2]))
