"""Branching exact rank-one-slice exchanges with Koszul lower bounds; characteristic zero."""
from pathlib import Path
from itertools import product,combinations
from math import comb
from sympy import Matrix,expand,groebner,symbols,sympify,factor_list
from flint import fmpq_mat
import json,argparse,random
P=argparse.ArgumentParser();P.add_argument('--case',default='118');P.add_argument('--limit',type=int,default=800);P.add_argument('--out',required=True);a=P.parse_args()
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
s0=Path('fmm_Ballard_ten_degree45_slice_locus.py').read_text();a.cap=30;exec(s0[s0.index('def classify('):s0.index('O={}\nfor ix')])
D=json.loads(Path('C-FMM-414-Ballard-ten-koszul-survivors.json').read_text())['survivors'][int(a.case)]
spec=dict(ids=D['ids'],mode=0,coords=[list(range(9)) for _ in range(3)])
# Avoid the strict concision audit on the initial 9×9×9 space: use the same physical terms directly.
T=[Matrix(9,9,lambda j,k:sum(int(terms[q][0][i])*int(terms[q][1][j])*int(terms[q][2][k]) for q in D['ids'])) for i in range(9)]
def rb(M):return fmpq_mat([[str(z) for z in row] for row in M.tolist()]).rank()
def mode(X,j):
 if j==0:return X
 if j==1:return [Matrix(X[0].cols,len(X),lambda k,i:X[i][v,k]) for v in range(X[0].rows)]
 return [Matrix(len(X),X[0].rows,lambda i,k:X[i][k,v]) for v in range(X[0].cols)]
def concise(X):
 for i in range(3):
  B=Matrix([list(y) for y in X]);I=list(B.T.rref()[1]);X=[X[j] for j in I]
  if not X:return []
  X=mode(X,1)
 return X
def key(T):return tuple([len(T),*T[0].shape,*[tuple(z) for z in T]])
def ft(n,b,c):return [n,b,c]
def ff(X,p):
 n=len(X);b,c=X[0].shape;I=list(combinations(range(n),p));J=list(combinations(range(n),p+1));D={w:j for j,w in enumerate(J)};Mat=Matrix.zeros(len(J)*c,len(I)*b)
 for j,I0 in enumerate(I):
  for i in range(n):
   if i in I0:continue
   j0=D[tuple(sorted((*I0,i)))];Mat[j0*c:(j0+1)*c,j*b:(j+1)*b]=(-1)**sum(k<i for k in I0)*X[i].T
 return rb(Mat)
def lb(X,cap):
 bb=0
 for m in range(3):
  Y=mode(X,m);n=len(Y)
  if n>cap:return {'mode':m,'flattening':n}
  if n<3:continue
  for p in (1,2,3):
   if p>n//2:continue
   d=comb(n-1,p);r=ff(Y,p)
   if r>cap*d:return {'mode':m,'koszul':p,'matrix_rank':r,'term_bound':d}
 return None
def candidates(X):
 d=len(X);b,c=X[0].shape;npoint=[]
 def can(u):return tuple(v/next(q for q in u if q) for v in u)
 for i in range(d):
  w=Matrix.eye(d)[:,i]
  if rb(X[i])==1:npoint.append(tuple(w))
 for i,j in combinations(range(d),2):
  for e in (-2,-1,1,2):
   w=tuple(int(k==i)+e*int(k==j) for k in range(d))
   if rb(X[i]+e*X[j])==1:npoint.append(w)
 if d<=7 and len(npoint)<4:
  z=symbols('q:'+str(d));M=sum((u*x for u,x in zip(z,X)),Matrix.zeros(b,c));es=[]
  for i,j in combinations(range(b),2):
   for k,l in combinations(range(c),2):
    q=expand(M[i,k]*M[j,l]-M[i,l]*M[j,k]);q and es.append(q)
  for i in range(d):
   S={z0:int(i==j) for j,z0 in enumerate(z[:i+1])};R,cc=classify([x.xreplace(S).expand() for x in es],z[i+1:]);
   for w0 in R:
    if w0['tags']!='linear':continue
    V=Matrix([sympify(w0['subs'].get(str(z0),S.get(z0,z0))) for z0 in z]);var=[symbols(i) for i in w0['vars']]
    for zz in product((0,-1,1),repeat=len(var)):
     if len(npoint)>30:break
     y=V.subs(dict(zip(var,zz)));npoint.append(tuple(y))
 return list(dict.fromkeys(can(tuple(map(sympify,q))) for q in npoint))
seen=set();count=[0,0];log=[]
def dfs(X,cap,depth,steps):
 X=concise(X)
 if not X:return None
 ky=(cap,key(X))
 if ky in seen or count[0]>=a.limit:return None
 seen.add(ky);count[0]+=1
 y=lb(X,cap)
 if y:return {'path':steps,'lower':y,'dimensions':[len(X),*X[0].shape],'nodes':count[0]}
 if not depth:return None
 for m in range(3):
  Y=mode(X,m)
  for vv in candidates(Y):
   A=sum((q*x for q,x in zip(vv,Y)),Matrix.zeros(*Y[0].shape));assert rb(A)==1
   i,j=next((i,j) for i,j in product(range(A.rows),range(A.cols)) if A[i,j])
   u,v=A[:,j],A[i,:].T
   for side in range(2):
    if side==0:
     if A.rows==1:continue
     B=Matrix.hstack(*u.T.nullspace()).T;Z=[B*y for y in Y]
    else:
     if A.cols==1:continue
     B=Matrix.hstack(*v.T.nullspace());Z=[y*B for y in Y]
    step={'mode':m,'direction':list(map(str,vv)),'side':side,'tensor_dimensions':[len(Y),*A.shape]}
    R=dfs(Z,cap-1,depth-1,[*steps,step])
    if R:return R
 return None
Q=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['119:1'];T0=list(map(sympify,Q['core']));R=list(map(sympify,Q['rankone_matrices']));T=[(T0[j]+(R[0] if j==3 else Matrix.zeros(6,6)))[1:,:] for j in range(4)]
print('root dimensions', [len(T),*T[0].shape],flush=True)
for j in range(3):print('rank1 root',j,candidates(mode(T,j)),flush=True)
res=dfs(T,7,5,[]);print('nodes',count[0],res,flush=True)
Path(a.out).write_text(json.dumps({'case':'119-shift-fixed','nodes':count[0],'certificate':res},indent=2))
