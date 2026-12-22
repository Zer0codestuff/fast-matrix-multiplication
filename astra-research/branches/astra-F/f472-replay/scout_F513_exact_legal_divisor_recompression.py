"""Rebase the concise axes at legal divisor points; avoid false rank loss from chart denominators."""
from pathlib import Path
from itertools import product, combinations
from fractions import Fraction as Q
from hashlib import sha256
import json
from flint import fmpq as Qf,fmpq_mat as M
p=Path(__file__).parent
P=p/'verify_F507_checkerboard_full_six.py'
Z=globals().copy();Z['__file__']=str(P);exec(compile(P.read_text().split('if len(sys.argv)>3:')[0],str(P),'exec'),Z)
G=Z['G'];D=G['H'];F=Z['F']
def fq(v):return Qf(v.numerator,v.denominator)
def sq(v):return Q(int(v.numerator),int(v.denominator))
def M0(X):return M([[fq(q)for q in row]for row in X])
def get(X):return [[sq(X[i,j])for j in range(X.ncols())]for i in range(X.nrows())]
def mr(A):
 R,r=M0(A).rref();return get(R)[:r]
def orth(A,n):
 R=mr(A);J=[next(j for j,w in enumerate(a)if w)for a in R]
 return [[Q(int(i==j))-sum(Q(int(i==k))*r[j]for r,k in zip(R,J))for i in range(n)]for j in range(n)if j not in J]
IX=G['IX']
fl=[]
for a in range(3):
 b,c=(a+1)%3,(a+2)%3;Z0=[]
 for i in range(16):
  R=[]
  for j,k in product(range(16),repeat=2):
   z=[0,0,0];z[a]=i;z[b]=j;z[c]=k
   R.append(256*z[0]+16*z[1]+z[2])
  Z0.append(R)
 fl.append(Z0)
def maps(X):
 L=[];I=[]
 for a in range(3):
  W=[[X[k]for k in r]for r in fl[a]]
  R,r=M0(W).transpose().rref()
  if r!=8:return r
  row=[next(i for i in range(16)if R[j,i])for j in range(8)]
  R,r=M0([W[i]for i in row]).rref();assert r==8
  col=[next(i for i in range(256)if R[j,i])for j in range(8)]
  Q0=M0([[W[i][j]for j in col]for i in range(16)])
  L0=Q0*M0([[W[i][j]for j in col]for i in row]).inv()
  L.append(get(L0));I.append(row)
 X0=[X[256*i+16*j+k]for i,j,k in product(*I)]
 return L,I,X0
groups=[
 [[[0,10],[1,8],[4,13],[7,11]], [[2,6],[3,15],[5,9],[12,14]]],
 [[[2,5],[3,14],[6,9],[12,15]], [[0,4],[1,7],[8,11],[10,13]]]
]
def projector(t,L,gr):
 FF=[]
 for a in range(2):
  a0=2*a
  q=Z['movetape'](a0,'L_channels'if a==0 else 'R_channels',[i+32 for pair in gr[a]for i in pair],*(F(fq(u))for u in t[2*a0:2*a0+2]))
  flag=[]
  for pair in gr[a]:
   W=[[sq(Z['ev'](x))for x in r]for j in pair for r in q[j]]
   N=orth(W,4)
   if len(N)!=2:return ('flag',a,pair,len(N))
   O=[[sum(N[j][k]*L[a][4*k+i if a==0 else 4*i+k][h]for k in range(4))for h in range(8)]for j,i in product(range(2),range(4))]
   V=orth(O,8)
   if len(V)!=2:return ('intersection',a,pair,len(V))
   flag.extend(V)
  F1=M0(flag).transpose()
  if not F1.det():return ('frame',a,F1.rank())
  FF.append(F1.inv())
 return FF
def det(A):return A.det()
def disc(S,J,K):
 A,B=[M0([[S[i][j][k]for j in J]for i in range(2)])for k in K]
 if not A.det():A=A+B
 if not A.det():A,B=B,A
 if not A.det():return None
 E=B*A.inv()
 return sq((E[0,0]+E[1,1])**2-4*E.det())
def frame(t,mp,gr):
 X=mp[2];W=projector(t,mp[0],gr)
 if not isinstance(W,list):return W
 A=[get(W[0]*M0([[X[64*i+8*j+k]for j in range(8)]for i in range(8)])*W[1].transpose())for k in range(8)]
 return A,W
def strip(A,a,i,par):
 I=[2*j+k for j,k in product(range(4),range(2))if (par[i][j] if a==0 else not par[j][i])]
 if a==0:S=[[[A[k][2*i+s][j]for k in range(8)]for j in I]for s in range(2)]
 else:S=[[[A[k][j][2*i+s]for k in range(8)]for j in I]for s in range(2)]
 Qs=[
 [[S[i][j][k]for j,k in product(range(4),range(8))]for i in range(2)],
 [[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)],
 [[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)]]
 R=[M0(q).rank()for q in Qs]
 if R!=[2,2,2]:return R,None,Qs[0]
 def pick(W):
  A,r=M0(W).transpose().rref();assert r==2
  return [next(i for i in range(A.ncols())if A[j,i])for j in range(2)]
 d=disc(S,pick(Qs[1]),pick(Qs[2]))
 return R,d,Qs[0]
def atlas(t,mp,gi,par):
 W=frame(t,mp,groups[gi]); 
 if not isinstance(W,list)and (not W or not isinstance(W[0],list)):return W
 A,B=W
 U=[[strip(A,a,i,par)for i in range(4)]for a in range(2)]
 patterns=[par,list(map(list,zip(*par)))];R=[]
 for a in range(2):
  pairs=[(i,j)for i,j in combinations(range(4),2)if patterns[a][i]==patterns[a][j]]
  R.append([M0(U[a][i][2]+U[a][j][2]).rank()for i,j in pairs])
 return dict(strips=[[list(s[:2])for s in w]for w in U],same_parity_join=R)
M0t=(Q(-1),)*6
base=maps(G['target'](M0t,IX))
par=[]
for gi in range(2):
 W=projector(M0t,base[0],groups[gi]);assert isinstance(W,list)
 V=[]
 for a in range(2):
  V.append([get(W[a]*M0([[s[a][j]]for j in base[1][a]]))[0:8]for s in G['A']])
 P=[[None]*4 for _ in range(4)]
 for i,j in product(range(4),repeat=2):
  A=any(any(V[1][h][2*j+k][0]for k in range(2))for h in groups[gi][0][i])
  B=any(any(V[0][h][2*i+k][0]for k in range(2))for h in groups[gi][1][j])
  assert A!=B,(gi,i,j,A,B)
  P[i][j]=int(A)
 assert all(sum(w)==2 for w in P+list(map(list,zip(*P))))
 par.append(P)
 print('mask',gi,P,flush=True)
 A=atlas(M0t,base,gi,P)
 assert all(r==[2,2,2] and d for e in A['strips']for r,d in e),A
cases=[]
for x1,y1,x2,y2 in [(-1,13,-2,-3),(-2,3,-2,-3),(2,3,4,5),(3,2,-2,3),(-2,-3,4,5),(4,5,3,2)]:
 x1,y1,x2,y2=map(Q,(x1,y1,x2,y2))
 cases.append(('left middle cubic',(Q(11),Q(21,11),x1,1/(2*x1-x1*x1)if x1!=2 else Q(0),x2,y2)))
 cases.append(('right outer cubic',(Q(11),Q(21,11),x1,y1,x2,1/(2*x2-x2*x2)if x2!=2 else Q(0))))
 yr=y1*(x1-1)**2+1-y1
 cases.append(('mixed outer&middle cubic',(-yr/(x1*(y1-1)),Q(21,11),x1,y1,x2,y2)))
 import sympy as sp
 T0=p/'verify_F512_same_parity_pairspan_divisor_scan.json'
 F0=json.loads(T0.read_text())[2]['gcd_factors'][2][0]
 xx,yy,zz,ww=sp.symbols('x1 y1 x2 y2')
 q=sp.Poly(F0.replace('^','**'),ww,xx,yy,zz).as_expr().subs({xx:x1,yy:y1,zz:x2})
 B=sp.Poly(q,ww);assert B.degree() in (0,1)
 if B.degree()==1:cases.append(('degree8 determinant divisor',(Q(11),Q(21,11),x1,y1,x2,Q(str(-B.nth(0)/B.nth(1))))))
K=[]
for label,t in cases:
 if any(q in (0,1)for q in t):continue
 dat=maps(G['target'](t,IX))
 if isinstance(dat,int):
  print(label,t,'support dimension change',dat,flush=True);continue
 row=[]
 for gi in range(2):
  try:A=atlas(t,dat,gi,par[gi])
  except (StopIteration,AssertionError,ZeroDivisionError)as e:A=('guard failure',str(e))
  row.append(A)
 print(label,t,[[v['same_parity_join'],[q[0]for w in v['strips']for q in w]] if isinstance(v,dict)else v for v in row],flush=True)
 K.append(dict(label=label,t=t,test=row))
(p/'scout_F513_exact_legal_divisor_recompression.json').write_text(json.dumps(K,default=str,indent=2)+'\n')
