"""Sparse exact 2x2 minor scout for C207."""
from collections import defaultdict
from pathlib import Path
from itertools import combinations
from sympy import symbols,Poly,groebner,sympify
from fractions import Fraction
import sys,argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--max-degree',type=int,default=3);P.add_argument('--max-gens',type=int,default=1000)
P.add_argument('--reduce',action='store_true');P.add_argument('--K',default='2,6');P.add_argument('--V',default='0,1,3,5,7')
a=P.parse_args()
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import make,matrix,cases,solve
from fmm_Ballard_split_reallocation_uniform import axpy
T,B=make(cases[4][0],0,1)
K,V=[tuple(map(int,t.split(','))) for t in (a.K,a.V)]
ops,sz,R,C,Z=max((solve(*matrix(T,K,V,False,2),seed=200+i,limit=61,variant=i%3,method=1) for i in range(3)),key=lambda e:e[1])
if sz!=59:print(sz,flush=True);sys.exit()
if a.reduce:
    for row in R:
        for j,q in list(row.items()):
            w={}
            for e,c in q.items():
                if e[1] or e[3]:continue
                k=tuple(0 if i in (6,7) else e[i]+e[i-2] if i in (8,9) else e[i] for i in range(len(Z)))
                v=w.get(k,0)+c
                if v:w[k]=v
                else:w.pop(k,None)
            if w:row[j]=w
            else:del row[j]
D={}
X=[i for i,n in enumerate(R) if n]
for i,j in combinations(X,2):
    Q,L=R[i],R[j]
    for k,l in combinations(sorted(Q.keys()|L.keys()),2):
        t=axpy({},Q.get(k,{}),L.get(l,{}))
        t=axpy(t,{q:-v for q,v in Q.get(l,{}).items()},L.get(k,{}))
        if not t:continue
        d=max(map(sum,t))
        if d>a.max_degree:continue
        q=max(t);u=t[q]
        g=tuple(sorted((e,c/u) for e,c in t.items()))
        if g not in D:D[g]=[i,j,k,l,str(-u)]
e0=sorted(D,key=lambda h:(max(sum(e) for e,_ in h),len(h),h))[:a.max_gens]
x=symbols('x:'+str(len(Z)))
def expand(t):
    F=0
    for e,w in t:
        for i,k in enumerate(e):
            if k:w*=x[i]**k
        F+=w
    return F
F=[expand(j) for j in e0]
O=dict(equations=len(D),shortlist=[(str(f),D[g]) for f,g in zip(F,e0)],basis=B,pivots=ops)
Path(a.out).write_text(json.dumps(O,default=str,indent=2))
print('sparse equations',len(D),'shortest',[str(f) for f in F[:15]],flush=True)
G=groebner(F,*x,domain='QQ')
O['groebner']=list(map(str,G));print('Groebner basis',len(G),O['groebner'][:32],flush=True)
Path(a.out).write_text(json.dumps(O,default=str,indent=2))
