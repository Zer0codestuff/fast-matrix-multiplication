"""Small exact polynomial residual of the constant-substitution certificate."""
import sys,argparse
from pathlib import Path
import numpy as np
from itertools import combinations
from sympy import symbols,Poly,groebner,fraction,together
from fractions import Fraction
import json
from hashlib import sha256
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--case',type=int,default=0)
P.add_argument('--mode',type=int,default=2);P.add_argument('--kind',type=int,default=2)
P.add_argument('--K',default='2');P.add_argument('--V',default='0,1,3,4,5,6,7')
P.add_argument('--goal',type=int,default=201);P.add_argument('--solve-degree',type=int,default=2)
P.add_argument('--gens',type=int,default=30);P.add_argument('--batch',type=int,default=1)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import make,matrix,cases,solve
J=lambda t:tuple(map(int,t.split(',')))
K,V=J(a.K),J(a.V)
T,Q=make(cases[a.case][0],a.mode,a.kind);p=(len(V)-1)//2
ops,sz,R,C,Z=max((solve(*matrix(T,K,V,False,p),seed=200+i,limit=a.goal,variant=i%3,method=1) for i in range(a.batch)),key=lambda e:e[1])
R=[r for r in R if r];U=sorted(set(j for r in R for j in r));n=len(Z)
x=symbols('x:'+str(n))
def expr(q):
  q0=0
  for e,c in q.items():
    u=c
    for v,k in zip(x,e):
        if k:u*=v**k
    q0+=u
  return q0
def poly(q):return Poly(q,*x,domain='QQ')
D={(i,j):expr(poly) for i,r in enumerate(R) for j,poly in r.items()}
Dval=[len(str(q)) for q in D.values()]
st=dict(total_ops=len(ops),constant_pivots=sz,residual_support=[len(R),len(U),len(D)],
        distinct_residual_polys=len(set(D.values())),residual_nvars=len(set().union(*[v.free_symbols if hasattr(v,'free_symbols') else set() for v in D.values()])),
        shortest_residual_entries=sorted(set(str(q) for q in D.values()),key=lambda z:(len(z),z))[:25],
        largest_residual_entry_chars=max(Dval,default=0),constant_certificate=ops,basis=Q)
print({j:q for j,q in st.items() if not j in ('constant_certificate','basis')},flush=True)
Path(a.out).write_text(json.dumps(st,default=str,indent=2))
if a.goal-sz not in (1,2) or a.goal-sz>a.solve_degree:sys.exit(0)
F=set()
def save(f):
    if f:
        f=poly(f)
        if f: F.add(f.monic().as_expr())
for i,j in D:
 for l,k in D:
    if a.goal-sz==1:save(D[i,j]);break
    if i<l and j!=k:save(D[i,j]*D[l,k]-D.get((i,k),0)*D.get((l,j),0))
st['distinct_minor_equations']=len(F)
FS=sorted(F,key=lambda r:(poly(r).total_degree(),len(poly(r).terms()),str(r)))[:a.gens]
print('equations',len(F),len(FS),[str(f) for f in FS[:12]],flush=True)
G=groebner(FS,*x,domain='QQ')
st.update(generators=[str(f) for f in FS],groebner=[str(f) for f in G],unit=any(f==1 for f in G))
Path(a.out).write_text(json.dumps(st,default=str,indent=2))
print('unit',st['unit'],st['groebner'][:10],flush=True)
