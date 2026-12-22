"""Verify the exact coupled four-buffer regrouping in nonzero symbolic gauges."""
from pathlib import Path
import itertools as it,json
import sympy as sp
u,v,x,y,s,g=sp.symbols('u v x y s g',nonzero=True)
def S(V):return sp.MutableSparseMatrix(3,3,V)
def op(a,b):return sp.Matrix(a)*sp.Matrix(b).T
# A basis [dominant-exclusive, opposite-exclusive, shared], likewise B.
a=[0,0,1];b=[0,0,1]
Am=[y-x,1,0];Bm=[v-u,1,0]
A2=[1,0,u];B2=[1,0,x]
A3=[1,0,v];B3=[1,0,y]
P0,P1,P2,P3=[op(A,B)for A,B in ((Am,b),(a,Bm),(A2,B2),(A3,B3))]
# c0=w, c1=w+s*l, c2=g*w+e, c3=-g*w+f. Gauge g rescales the nonzero opposing arrows.
Am=[g*(y-x),1,0];Bm=[g*(v-u),1,0]
P0=op(Am,b);P1=op(a,Bm)
X=[P0+P1+g*(P2-P3), s*P1, P2, P3]
Y=[op([0,1,g*(u*x-v*y)],b)+op(a,[0,1,0]),s*op(a,[0,1,0])+s*op(a,[g*(v-u),0,0]),P2,P3]
assert all((A-B).applyfunc(sp.expand).is_zero_matrix for A,B in zip(X,Y))
T=json.loads(Path('FMM-A1715-four-crossing-full-mode-color-census-result.json').read_text())
open_=[]
for C in T['orbits']:
    if C['component']!=[4]:continue
    V=C['profile'];k={h for h in range(2)if any(z[h]==3 for z in V)}
    if len(k)<2:continue
    assert sum(z[0]==3 for z in V)==sum(z[1]==3 for z in V)==1
    D=[z for z in V if 3 in z[:2]];O=[z for z in V if 3 not in z[:2]]
    color=O[0][0]
    assert color in (1,2) and all(z[0]==z[1]==color for z in O)
    assert all(z[2]==3-color for z in D) and all(z[2]&(3-color)for z in O)
    open_.append(V)
assert len(open_)==3
print('coupled-both-orientation support orbits',len(open_),'symbolic regrouping exact',flush=True)
with Path('FMM-A1718-connected-four-full-mode-symbolic-replay-result.json').open('x')as file:json.dump(dict(orbits=open_,symbolic=True),file,indent=2)
