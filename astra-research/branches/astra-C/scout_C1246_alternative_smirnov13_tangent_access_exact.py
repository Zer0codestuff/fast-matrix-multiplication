#!/usr/bin/env python3
"""Alternate Thm2+classical BCLR 8+5 width4 rank13 source, exact tangent access."""
import ast
from fractions import Fraction
from pathlib import Path
from collections import defaultdict
from itertools import product
import argparse,json
import scout_C1242_smirnov_12_local_moving_short_tangent as Q
import scout_C1245_smirnov12_coupled_center_leaf_repair as R
import scout_C1244_smirnov12_curvature_tangent_repair as H

def fromoutputs(A,B,Co):
    def t(s):return [(int(i),int(e),Fraction(c)) for i,e,c in [k.split(',') for k in s.split()]]
    C=[[] for _ in A]
    for j,s in Co.items():
        for i,k,v in t(s):C[i-1].append((j,k,v))
    return list(zip(map(t,A),map(t,B),C))
def ext(file,name):
    x=ast.parse(Path(file).read_text())
    for z in x.body:
        if isinstance(z,ast.Assign) and len(z.targets)==1 and isinstance(z.targets[0],ast.Name) and z.targets[0].id==name:
            return fromoutputs(*(ast.literal_eval(a) for a in z.value.args))
    raise NameError(name)
def load():
    X8=ext('../astra-E/F757_verify_width6_geometric_upper19.py','X8')
    Y5=ext('../astra-E/F770_width6_allchar_BCLR_cross_jet_scout.py','Y5')
    row=lambda S:[(j+20,e,v) for j,e,v in S]
    return X8+[(row(A),B,row(C)) for A,B,C in Y5]
def verify(T):
    Z=defaultdict(Fraction)
    for x in T:
        for (i,p,a),(j,q,b),(k,r,c) in product(*x): Z[i,j,k,p+q+r]+=a*b*c
    E={(10*w+j,10*j+i,10*w+i,0):1 for w,j,i in product(range(1,5),range(1,3),range(1,3))}
    assert {q:z for q,z in Z.items() if z and q[-1]<=0}==E
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--gauge',nargs=5,type=int,default=[0]*5);A.add_argument('--ram',type=int,default=1);a=A.parse_args()
    *eta,x,y=a.gauge;W=((*eta,0),(x,0),(y,0),a.ram);verify(load());Q.load=R.load=H.load=load
    assert Q.valid(W)>0
    out=[]
    for m in (False,True):
        T=Q.calc(W,m,True); U=R.calc(W,m,[],True)
        out.append(dict(mirror=m,tangent=T,curvature=U))
        print(m,[(r['term'],r.get('margin','-')) for r in T],[(r['term'],r['solved'],r.get('good',False),r['available']) for r in U],flush=True)
    Path('C-FMM-1246-ALTERNATE-SMIRNOV13-TANGENT-AND-CURVATURE.json').write_text(json.dumps(out,indent=2)+'\n')
