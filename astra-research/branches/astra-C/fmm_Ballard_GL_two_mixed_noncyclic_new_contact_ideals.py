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
def Minors(M):
 return [z for s in combinations(range(9),3) if (z:=M[list(s),:].det())!=0]
D=[]
for (i,j),G0 in A[0].items():
 for k in range(23):
  if k in (i,j):continue
  for m in (1,2):
    H=Matrix.hstack(T[i][m],T[j][m],T[k][m])
    G=list(groebner(G0+Minors(H),*W,domain='QQ'))
    if G==[1]:continue
    D.append(dict(pair=[i,j],other=k,other_mode=m,plane_conditions=list(map(str,G))))
    print(i,j,k,m,[str(factor(f)) for f in G],flush=True)
Path(a.out).write_text(json.dumps(D,indent=2))
print('contact routes',len(D),flush=True)
