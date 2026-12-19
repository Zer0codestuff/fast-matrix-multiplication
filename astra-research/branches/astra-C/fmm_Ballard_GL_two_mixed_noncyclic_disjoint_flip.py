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
def require_intersection(X,Y,G):
    if X.cols==1 and Y.cols==1:
        Mat=X.row_join(Y);d=2
    elif X.cols==2 and Y.cols==2:
        Mat=X.row_join(Y);d=4
    else:
        Mat=X.row_join(Y);d=3
    for R in combinations(range(9),d):
        f=Mat[list(R),:].det(method='domain-ge')
        if not f:continue
        f=G.reduce(f.expand())[1]
        if f==0:continue
        G=groebner(list(G)+[f],*W,domain='QQ')
        if list(G)==[1]:return G
    return G
def append_pair(pair,mode):
    i,j=pair
    return [Matrix.hstack(T[i][h],T[j][h]) if h!=mode else T[i][h] for h in range(3)]
choices=[];cand=[];n=0;feas=0
for P0,GP in A[0].items():
    X=append_pair(P0,0)
    for m in range(3):
      for Q1,GQ in A[m].items():
        if set(P0)&set(Q1):continue
        G=groebner(GP+GQ,*W,domain='QQ')
        if list(G)==[1]:continue
        feas+=1;Y=append_pair(Q1,m)
        for h,k in combinations(range(3),2):
            R=require_intersection(X[h],Y[h],G)
            n+=1
            if list(R)==[1]:continue
            R=require_intersection(X[k],Y[k],R)
            if list(R)==[1]:continue
            z=dict(first=P0,second=Q1,second_mode=m,target_modes=[h,k],
                   locus=[str(factor(f)) for f in R])
            cand.append(z);print(z,flush=True)
O=dict(pair_compatibility=feas,plane_checks=n,candidate_loci=cand)
Path(a.out).write_text(json.dumps(O,indent=2))
print({k:v if k!='candidate_loci' else len(v) for k,v in O.items()},flush=True)
