"""Exact necessary Q-span rank≤2 for W=4, invertible maps, both kernel Fermat lines swapped."""
from pathlib import Path
from itertools import permutations,product,combinations
import sympy as s,json
w,l,m,n,h=s.symbols('w l m n h');Q=s.QQ.frac_field(l,m,n);p=s.Poly(w*w+w+1,w,domain=Q)
def res(u):a,b=s.fraction(s.cancel(u));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(p)).rem(p).as_expr().expand()
H=s.Matrix([[0,w,0,0],[w*w,0,0,0],[0,0,0,w],[0,0,w*w,0]]);K=s.Matrix([[1,0],[0,1],[0,-1],[-1,0]]);MX=s.Matrix([[1/(1+w),0],[0,1/(1+w*w)],[0,w*w/(1+w*w)],[w/(1+w),0]]).applyfunc(res);assert (K.T*H*MX).applyfunc(res)==s.zeros(2,2)

def row(t):return s.Matrix([[-1,t]])/3

def col(t):return s.Matrix([[t*t,-1]])

def cent(t):return -2*s.Matrix([[t,t*t]])/3

def Gz(x,y,L):return sum(x[i]*y[i]*L[i] for i in range(4))

out={};
for j in range(3):
 a0=-w**j;b0=-w**(-j);L=s.Matrix([[1,0],[0,1],[0,a0],[b0,0]]);U=(H.T*K).row_join(H*L);dt=res(U.det());
 if not dt:print(j,'incompatible rank',flush=True);continue
 MY=s.Matrix([[1/(1+w*w),0],[0,1/(1+w)], [0,-w*a0/(1+w)],[-w*w*b0/(1+w*w),0]]).applyfunc(res);assert (MY.T*H*L).applyfunc(res)==s.zeros(2,2)
 for perm in permutations(range(3)):
  W=[];A=[(row(w**i),col(w**perm[i])/g) for i,g in enumerate((l,m,n))];B=[(col(w**i),row(w**perm[i])*g) for i,g in enumerate((l,m,n))];C=[(cent(w**i),cent(w**perm[i])) for i in range(3)];
  for z0,u in product(range(2),repeat=2): # z0 0 X or 1 Y; u coordinates i
   X=s.zeros(2,2)
   for i,j0 in product(range(2),repeat=2):
    z=MX[:,u] if z0==0 else MY[:,u];v0=Gz(z,MY[:,i],MX[:,j0]);
    for (a,b),(c,d),(f,g) in zip(A,B,C):
     if z0==0:v0+=f[u]*b[i]*c[j0]+g[i]*a[j0]*c[u]+f[j0]*a[u]*d[i]
     if z0==1:v0+=g[u]*b[i]*c[j0]+g[i]*a[j0]*d[u]+f[j0]*b[u]*d[i]
    X[i,j0]=res(v0)
   W.append(s.Matrix(list(X)))
  M=s.Matrix.hstack(*W);P=[]
  for I,J in product(combinations(range(4),3),repeat=2):
   x0=res(M[list(I),list(J)].det(method='domain-ge'));num=s.factor(s.fraction(s.cancel(x0))[0]);
   if num and num not in P:P.append(num)
  print(j,perm,'equations',len(P),flush=True);G=s.groebner([*P,w*w+w+1,1-h*l*m*n],h,l,m,n,w,domain='QQ',order='grevlex');print('basis',list(G),flush=True)
  out[f'{j}:{perm}']={'equations':list(map(str,P)),'basis':list(map(str,G))};Path('C-FMM-601-repeatP-W4-both-swapped-Qrank.json').write_text(json.dumps(out,indent=2))
