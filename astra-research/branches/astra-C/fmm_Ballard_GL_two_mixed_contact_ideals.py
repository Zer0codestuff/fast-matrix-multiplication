"""Exact contact strata in the continuous cyclic GL2 mixed Ballard family."""
import sys,argparse,json
from pathlib import Path
from itertools import combinations
from sympy import symbols,groebner,factor,Matrix,sympify
P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_GL_two_mixed_family import terms,rot
t,u,v=symbols('t u v')
i,j,k=3,10,18
aa,bb,cc=[Matrix(q.tolist()) for q in terms[i]]
dd,ee,ff=[Matrix(q.tolist()) for q in terms[j]]
g=[Matrix(q.tolist()) for q in terms[k]]
C=cc+ff;w=(1-t)*bb+t*ee
X=[aa+u*g[0],(1-u*v)*w+v*g[1],C]
Y=[(-v)*aa+(1-u*v)*g[0],(-u)*w+g[1],C]
Z=[aa,bb-ee,t*cc+(t-1)*ff]
T=[[Matrix(q.tolist()) for q in terms[l]] for l in range(23)]
for r in range(3):
    for l,P0 in zip((i,j,k),(X,Z,Y)):
        T[rot(l,r)]=[P0[(h-r)%3] for h in range(3)]
A={}
for i,j in combinations(range(23),2):
    Q=[]
    for p,q in combinations(range(9),2):
        f=T[i][0][p]*T[j][0][q]-T[i][0][q]*T[j][0][p]
        if f:Q.append(f)
    G=list(groebner(Q,t,u,v,domain='QQ'))
    if G==[1]:continue
    A[(i,j)]=G
B=[];D=[]
for (i,j),G in A.items():
    for m in (1,2):
        H=tuple(sorted((rot(i,m),rot(j,m))))
        if H in A:
            R=list(groebner(G+A[H],t,u,v,domain='QQ'))
            B.append(dict(pair=[i,j],rotation=m,rotated=H,groebner=list(map(str,R))))
            if R!=[1]:D.append(B[-1])
print('single-mode contact ideals',len(A), 'two-mode overlap loci',len(D),flush=True)
for p,z in A.items():print(p,[str(factor(x)) for x in z],flush=True)
O=dict(one_mode=[dict(pair=p,groebner=list(map(str,G))) for p,G in A.items()],pair_checks=B,double_contacts=D)
Path(a.out).write_text(json.dumps(O,indent=2))
