"""Noncyclic two-generation mixed family with nine independent parameters."""
import sys,argparse,json
from pathlib import Path
from itertools import combinations
from sympy import symbols,groebner,factor,Matrix,sympify
P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_GL_two_mixed_family import terms,rot
t=symbols('t:3');u=symbols('u:3');v=symbols('v:3')
W=t+u+v
i,j,k=3,10,18
aa,bb,cc=[Matrix(q.tolist()) for q in terms[i]]
dd,ee,ff=[Matrix(q.tolist()) for q in terms[j]]
g=[Matrix(q.tolist()) for q in terms[k]]
C=cc+ff
T=[[Matrix(q.tolist()) for q in terms[l]] for l in range(23)]
for r in range(3):
    w=(1-t[r])*bb+t[r]*ee
    X=[aa+u[r]*g[0],(1-u[r]*v[r])*w+v[r]*g[1],C]
    Y=[(-v[r])*aa+(1-u[r]*v[r])*g[0],(-u[r])*w+g[1],C]
    Z=[aa,bb-ee,t[r]*cc+(t[r]-1)*ff]
    for l,P0 in zip((i,j,k),(X,Z,Y)):
        T[rot(l,r)]=[P0[(h-r)%3] for h in range(3)]
A=[]
for m in range(3):
 D={}
 for i,j in combinations(range(23),2):
    Q=[]
    for p,q in combinations(range(9),2):
        f=T[i][m][p]*T[j][m][q]-T[i][m][q]*T[j][m][p]
        if f:Q.append(f)
    G=list(groebner(Q,*W,domain='QQ'))
    if G==[1]:continue
    D[(i,j)]=G
 A.append(D)
 print('mode',m,'contacts',len(D),flush=True)
B=[]
for m,n in combinations(range(3),2):
 for pair in set(A[m])&set(A[n]):
    G=list(groebner(A[m][pair]+A[n][pair],*W,domain='QQ'))
    if G==[1]:continue
    d=dict(modes=[m,n],pair=pair,groebner=list(map(str,G)))
    B.append(d);print(d,flush=True)
O=dict(one_mode=[{str(p):list(map(str,g)) for p,g in D.items()} for D in A],double_contacts=B)
Path(a.out).write_text(json.dumps(O,indent=2))
print('overlap',len(B),flush=True)
