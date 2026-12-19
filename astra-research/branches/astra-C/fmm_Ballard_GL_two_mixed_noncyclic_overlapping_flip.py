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
def require(M,d,G):
 for S in combinations(range(9),d):
    f=M[list(S),:].det(method='domain-ge')
    if not f:continue
    f=G.reduce(f.expand())[1]
    if f:
        G=groebner(list(G)+[f],*W,domain='QQ')
        if list(G)==[1]:return G
 return G
def available(P,Q,m):
 return A[m].get(tuple(sorted((P,Q))),[1])
routes=json.loads(Path('C-FMM-271-Ballard-mixed-noncyclic-new-contact-ideals.json').read_text())
D=[];alltested=0
for Z in routes:
 i,j=Z['pair'];k=Z['other'];m=Z['other_mode'];n=3-m
 G=groebner([sympify(q) for q in Z['plane_conditions']],*W,domain='QQ')
 for l in range(23):
    if l in (i,j,k):continue
    A0=Matrix.hstack(T[i][0],T[k][0],T[l][0])
    B0=Matrix.hstack(T[i][n],T[j][n],T[k][n],T[l][n])
    GL=require(A0,3,G);GB=require(B0,4,G);GC=groebner(list(G)+available(k,l,m),*W,domain='QQ')
    S=[]
    for label,one,two in [('outer legs',GL,GB),('shared+A',GC,GL),('shared+other',GC,GB)]:
        if list(one)==[1] or list(two)==[1]:continue
        L=groebner(list(one)+list(two),*W,domain='QQ')
        if list(L)!=[1]:S.append(dict(target=label,necessary_locus=list(map(str,L))))
    alltested+=3
    if S:
        d=Z|dict(merge_with=l,conditions=S)
        D.append(d);print(d,flush=True)
Path(a.out).write_text(json.dumps(dict(candidate_loci=D,count=alltested),indent=2))
print('necessary conditions',alltested,'routes with survivors',len(D),flush=True)
