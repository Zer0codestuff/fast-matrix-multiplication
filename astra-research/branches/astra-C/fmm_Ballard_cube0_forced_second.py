"""Remaining two-dimensional quotient chart for the forced plane of T2+cube0."""
import sys,argparse,math
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
import numpy as np
from sympy import symbols,Poly,groebner,sympify
import json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--mode',default='0,1,2')
P.add_argument('--max-rank-tests',type=int,default=10)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import make,matrix,cases,solve
from fmm_Ballard_split_reallocation_uniform import mrank,axpy
T,B=make(cases[4][0],0,1)
K=[2,6];V=[0,1,3,4,5,7]
graph=np.array([[-1,0],[0,0],[0,1],[0,0],[0,-1],[0,-1]])
D=T[V]-np.einsum('ij,jbc->ibc',graph,T[K]);A=np.zeros_like(D);F=np.zeros_like(D)
A[3]=-T[2];F[3]=-T[6]
def init(N,p):
    d,b,c=N[0].shape
    O=[matrix(v,(),tuple(range(d)),True,p) for v in N]
    rows=[{} for _ in range(O[0].shape[0])];cols=[set() for _ in range(O[0].shape[1])]
    Z=[(0,0),(1,0),(0,1)]
    for i,j in zip(*np.where((O[0]!=0)|(O[1]!=0)|(O[2]!=0))):
        rows[i][j]={t:Fraction(int(v[i,j])) for t,v in zip(Z,O) if v[i,j]}
        cols[j].add(i)
    return rows,cols,Z[0]
if __name__=='__main__':
 O=[]
 for m in map(int,a.mode.split(',')):
  for d in sorted({min(8,D.shape[m]),min(7,D.shape[m]),6,5},reverse=True):
    if d>D.shape[m]:continue
    for V0 in combinations(range(D.shape[m]),d):
      JJ=[np.moveaxis(TT,m,0)[list(V0)] for TT in (D,A,F)]
      p=(d-1)//2;q=math.comb(d-1,p);limit=10*q+1
      h=mrank(matrix(JJ[0],(),tuple(range(d)),True,p))
      u=max([h]+[mrank(matrix(JJ[0]+x*JJ[1]+y*JJ[2],(),tuple(range(d)),True,p)) for x,y in ((1,1),(-1,2))]);
      if u<limit:continue
      cert,sz,R,C,Z=solve(*init(JJ,p),seed=212,limit=limit,method=1)
      f=dict(mode=m,coords=V0,p=p,rankgoal=limit,rank_numeric=h,rank_generic_scout=u,rank_uniform=sz,pivots=cert)
      if limit-sz in (1,2):
        X=[i for i,R0 in enumerate(R) if R0];EE={}
        def add(f,i,j,k,l):
          if f:
            u=f[max(f)]
            z=tuple(sorted((e,c/u) for e,c in f.items()))
            EE[z]=[i,j,k,l,str(u)]
        if limit-sz==1:
          for i in X:
            for j,q in R[i].items():add(q,i,None,j,None)
        elif limit-sz==2:
          for i,j in combinations(X,2):
            Q,L=R[i],R[j]
            for k,l in combinations(sorted(Q.keys()|L.keys()),2):
                u=axpy({},Q.get(k,{}),L.get(l,{}))
                u=axpy(u,{q:-v for q,v in Q.get(l,{}).items()},L.get(k,{}))
                add(u,i,j,k,l)
        x,y=symbols('a b')
        ff={sum(v*x**e[0]*y**e[1] for e,v in k):w for k,w in EE.items()}
        G=list(map(str,groebner(list(ff),x,y,domain='QQ')))
        f.update(groebner=G,minor_expressions={str(k):w for k,w in ff.items()})
      O.append(f)
      print({k:v for k,v in f.items() if k not in ('pivots','minor_expressions')},flush=True)
      Path(a.out).write_text(json.dumps(O,default=int,indent=2))
      if sz>=limit or f.get('groebner')==['1']:sys.exit(0)
      if len(O)>=a.max_rank_tests:sys.exit(0)
