"""Exact polynomial-minor certificates for every nonzero specialization of the Smirnov residual."""
import json,itertools,random,sympy as s
from fractions import Fraction
R=json.load(open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json'));x=s.Symbol('x')
D=[6,9,6];T={}
for j,L in R['by_power'].items():
 k=int(j)
 if not k:continue
 for a,b,c,v in L:T[a,b,c]=T.get((a,b,c),0)+v*x**k
DOC=[]
for mode in range(3):
 a,b=[j for j in range(3)if j!=mode]
 F=s.zeros(D[mode],D[a]*D[b])
 for p,v in T.items():F[p[mode],D[b]*p[a]+p[b]]=v
 N=F.subs(x,1).rank();assert N==[6,8,6][mode]
 G=0;C=[]
 rng=random.Random(680+mode)
 for z in range(72):
  t=[1,-1,2,-2,3,-3][z%6]
  A=list(range(D[mode]));B=list(range(D[a]*D[b]))
  if z:rng.shuffle(A);rng.shuffle(B)
  J=F.extract(A,B);I0=list(J.subs(x,t).rref()[1])[:N]
  if len(I0)<N:continue
  C0=[B[j]for j in I0]
  I0=list(F[:,C0].subs(x,t).T.rref()[1])[:N];assert len(I0)==N
  f=s.factor(F.extract(I0,C0).det(method='domain-ge'))
  assert f!=0
  G=s.gcd(G,f)
  C.append(dict(rows=I0,cols=C0,minor=str(f),gcd=str(s.factor(G))))
  if len(s.Poly(G,x).terms())==1:break
 print(mode,N,len(C),s.factor(G),flush=True)
 DOC.append(dict(mode=mode,minor_size=N,minors=C,gcd=str(s.factor(G)),uniform_nonzero=len(s.Poly(G,x).terms())==1))
with open('FMM-A680-Smirnov-233-exact-error-minors.json','x')as f:json.dump(DOC,f,indent=2);f.write('\n')
