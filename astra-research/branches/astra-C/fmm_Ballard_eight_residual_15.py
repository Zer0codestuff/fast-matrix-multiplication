"""One-pivot residual chart for the last eight-subset of max dimension six."""
import sys,argparse
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from sympy import symbols,Poly, groebner, Matrix
import numpy as np
import json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
a=P.parse_args()
sys.argv=[__file__,'--source',a.source,'--out',a.out,'--max-dim','6']
from fmm_Ballard_eight_uniform import make,matrix,cases as lastcases,solve,charts,mrank
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import solve as solve_unit
ids,goal=lastcases[15];assert ids==(1,2,3,5,10,11,13,18) and goal==7
T,B=make(ids,0,1);K=(4,);V=(0,1,2,3,5);p=2
o=[]
for t in range(3):
 ops,sz,R,C,Z=solve_unit(*matrix(T,K,V,False,p),seed=243+t,limit=37,variant=t,method=1)
 if sz>=36:break
assert sz>=36
st=dict(ids=ids,mode=0,kind=1,chart=K,kept=V,p=p,pivots=ops,rank_uniform=sz,basis=B)
if sz==36:
 x=symbols('a:5')
 S={}
 def ro(Q):
    a=0
    for e,v in Q.items():
        for u,w in zip(x,e):
            if w:v*=u**w
        a+=v
    return a
 for i,D in enumerate(R):
    for j,q in D.items():
        pol=Poly(ro(q),*x,domain='QQ')
        assert pol
        S[str(pol.monic().as_expr())]=[i,j,str(pol.LC())]
 G=groebner(list(S),*x,domain='QQ');st.update(minors=S,groebner=list(map(str,G)))
 print(ids,sz,list(G),flush=True)
Path(a.out).write_text(json.dumps(st,default=str,indent=2))
