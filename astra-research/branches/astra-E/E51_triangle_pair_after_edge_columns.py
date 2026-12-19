"""Fully selected triple after edge/column port: exact pair spans, no fitting."""
from itertools import permutations,product
from pathlib import Path
from collections import defaultdict
import json
from sympy import Matrix
from E38_odd_multishear_cubic_pair_identity import Form,U,dirs,parts
from fractions import Fraction as F
p=Path(__file__).resolve().parent
class View:
 def __init__(self,j):self.j=j
 def entry(self,b,i,j):
    e=dirs.index((i,j))
    if self.j==0 and b==3:return Form({4*e+2:-1})
    if self.j==2:return Form({4*e+(b&~1):1 if b%2==0 else -1})
    return Form({4*e+b:1})
def factors(t):
 k,V,r=t;X,Y,Z=[View(j)for j in range(3)]
 if k=='cube':return U._cycle(X,*V,r),U._cycle(Y,*V,r),(-1 if r else 1)*U._cycle(Z,*V,r)
 if k=='tri':return U._mixed_factors((X,Y,Z),*V,r)
 i,j=V;k=3 if r==2 else 0;A=2*X.entry(k,j,i)+Form({24:2,25+6*(k==3)+j:-1,28+6*(k==3)+i:-1});return (A,*parts(t))
def M0(T,j):
 a,b=(j+1)%3,(j+2)%3
 H=[{(i,k):c*d for (i,c),(k,d)in product(t[a].items(),t[b].items())for i0 in [i]if c*d}for t in T]
 I=sorted(set().union(*H));return Matrix([[g.get(i,0)for g in H]for i in I])
def run():
 J=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));sets=[[((a,tuple(b),c),w) for (a,b,c),w in R['terms']]for R in J];D=[]
 a,b=[[t for t,w in X if t[0]!='edge'] for X in sets]
 C={t:factors(t)for X in sets for t,w in X}
 for t,u in product(a,b):
    T={tag:list(x)for tag,x in C.items()}
    for L,piv in zip(sets,(t,u)):
       k=next(w for x,w in L if x==piv)
       for q,w in L:
          if q!=piv:T[q][0]=T[q][0]-w*k*T[piv][0]
       del T[piv]
    T={t:x for t,x in T.items() if all(x)}
    dims=[M0(list(T.values()),j).rank()for j in range(3)]
    pure=[x for t,x in T.items()if t[0]!='edge']
    dim_pure=[M0(pure,j).rank()for j in range(3)]
    D.append(dict(pivots=[t,u],full_rank=dims,full_n=len(T),pure_rank=dim_pure,pure_n=len(pure)))
 print([(k,min(d[k][i]for d in D),max(d[k][i]for d in D))for k in ('full_rank','pure_rank')for i in range(3)],flush=True)
 (p/'E51-triangle-pair-edge-column-exact.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run()
