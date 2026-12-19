"""Finite local necessary test for C440: enlarge two free pairs to four cross pairs."""
from itertools import product
import argparse,json,random
from sympy import symbols, Matrix, factor, Poly, cancel, QQ
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--symbolic',action='store_true');P.add_argument('--dual',action='store_true');P.add_argument('--set',default='');P.add_argument('--no-u',action='store_true');P.add_argument('--test-cubic',type=int);a=P.parse_args()
u,k,q,s,t=symbols('u k q s t')
H,X,Y,E,F=([int(i==j) for i in range(5)] for j in range(5))
def mul(q,L):return [q*v for v in L]
def add(*ls):return list(map(sum,zip(*ls)))
reps=[ij for ij in product(range(5),repeat=3) if ij==min(ij,ij[1:]+ij[:1],ij[2:]+ij[:2])]
def cyc(A,B,C):return [A[i]*B[j]*C[l]+A[j]*B[l]*C[i]+A[l]*B[i]*C[j] for i,j,l in reps]
left=[add(X,mul(-k,E)),add(H,mul(q*s/2,Y),mul(-t/2,E))]
right=[add(Y,mul(-k,F)),add(H,mul(q*t/2,X),mul(-s/2,F))]
U=[add(X,mul(s,H)),add(Y,mul(t,H))]
Q=(Y,X),(add(mul(u,F),mul(-1,Y)),add(mul(u,E),mul(-1,X)))
M=Matrix.hstack(*(Matrix(cyc(L,A,B)) for A,B in [*product(left,right),*Q,(E,F)] for L in (H,X,Y,E,F)),*(Matrix(cyc(*ls)) for ls in [(U[0],)*3,(U[0],U[0],U[1]),(U[0],U[1],U[1]),(U[1],)*3]))
B=Matrix(add(cyc(H,X,F),mul(-1,cyc(H,E,Y))))
special={dict((str(v),v) for v in (u,k,q,s,t))[w]:__import__('sympy').sympify(v,locals={str(x):x for x in (u,k,q,s,t)}) for w,v in [c.split('=') for c in a.set.split(',') if c]}
M=M.subs(special)
if a.no_u: M=M[:,:-4]
if a.test_cubic is not None:
 j=M.cols-4+a.test_cubic; nextB=M[:,j];M=M[:,[i for i in range(M.cols) if i!=j]].row_join(B);B=nextB
Z=[];gen=random.Random(440)
for i in range(0 if a.dual else 30):
 vals=[gen.randint(-3,3) or 1 for _ in range(5)]
 if i>=15: vals[i%5]=0
 D=M.subs(dict(zip((u,k,q,s,t),vals)));Z.append(dict(vals=vals,r=D.rank(),aug=D.row_join(B).rank()))
print(reps,len(reps),[(e['vals'],e['r'],e['aug']) for e in Z],flush=True)
if not a.dual: Path(a.out).write_text(json.dumps(Z,indent=2))
if a.symbolic:
 import sympy as sp
 from sympy.polys.matrices import DomainMatrix
 K=QQ.frac_field(u,k,q,s,t);A=DomainMatrix.from_Matrix(M.row_join(B)).convert_to(K)
 R,piv=A.rref(); print('piv',piv,flush=True)
 if M.cols in piv: print('generic inconsistent',flush=True)

if a.dual:
 from sympy.polys.matrices import DomainMatrix
 K=QQ.frac_field(u,k,q,s,t)
 N=M.row_join(B).T
 V=Matrix([0]*M.cols+[1]);best=None
 for i in range(8):
  perm=list(range(N.cols))
  if i%2: gen.shuffle(perm)
  if i%3==2: perm.sort(key=lambda j:sum(bool(v) for v in N[:,j]))
  A=DomainMatrix.from_Matrix(N[:,perm].row_join(V)).convert_to(K)
  T,piv=A.rref();T=T.to_Matrix(); assert max(piv)<N.cols
  X0=[(perm[j],factor(T[ii,-1])) for ii,j in enumerate(piv) if T[ii,-1]]
  d=factor(__import__('sympy').lcm([v.as_numer_denom()[1] for _,v in X0]));X=[(n,cancel(v*d)) for n,v in X0]
  sc=(len(str(d)),sum(len(str(v)) for n,v in X),len(X))
  if best is None or sc<best:
   best=sc
   print('candidate',i,sc,d,flush=True)
   Z=Matrix([0]*N.cols)
   for n,v in X:Z[n]=v
   assert all(cancel(x)==0 for x in N*Z-d*V)
   Path(a.out).write_text(json.dumps(dict(gap=str(d),weights=[[reps[n],str(v)] for n,v in X]),indent=2))
