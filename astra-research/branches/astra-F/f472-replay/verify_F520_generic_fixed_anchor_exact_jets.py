"""Exact Q obstruction/integrability jets at the all-six-moved rational tape."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
from flint import fmpq as Qf,fmpq_poly as QP,fmpq_mat as M,nmod_mat as NM
from time import monotonic
import json,sys
p=Path(__file__).parent
P=p/'verify_F519_generic_rational_four_fixed_core_tangent.py'
S=globals().copy();S['__file__']=str(P);exec(compile(P.read_text().split('C=M([[fq(v)')[0],str(P),'exec'),S)
X0=S['X0'];J=S['J'];B=S['B'];A=S['A'];L=S['L'];IX=S['IX'];SS=S['SS']
def qf(v):return Qf(v.numerator,v.denominator)
def sq(v):return Q(int(v.numerator),int(v.denominator))
def M0(X):return M([[qf(v)for v in q]for q in X])
def mod(X,p):
 q=0
 for row in X:
  for v in row:
   if v.denominator%p==0:q+=1
 if q:return None
 return NM([[int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in r]for r in X],p)
def PIV(A):
 Q,n=A.rref();return [next(j for j in range(Q.ncols())if Q[i,j])for i in range(n)]
q=next(q for q in (1009,101,1031,1069,65521)if mod(X0,q) is not None)
CC=PIV(mod(X0,q));RR=PIV(mod([[r[c]for c in CC]for r in X0],q).transpose())
FF=[i for i in range(len(J))if i not in CC]
assert len(CC)==351 and len(FF)==1
P=M0([[X0[i][j]for j in CC]for i in RR]);V=P.inv()
K=M0(X0)
E=[[[QP([qf(x)])for x in r]for r in s]for s in B]
Wn=[[[qf(v)for v in r]for r in c]for c in L]
def native(E):
 return [[[sum(x*y for x,y in zip(r,s[a]))for r in Wn[a]]for a in range(3)]for s in E]
def nth(E,n):
 E0=[sum((u[i]*v[j]*w[k])[n]for u,v,w in E)for i,j,k in IX]
 T0=native(E)
 return E0+[sum(c*(T0[j][a][v[0][s[0]]]*T0[j][a][v[1][s[1]]]*T0[j][a][v[2][s[2]]])[n]for s,c in SS)for j,a,v in A]
C=[]
stop=int(sys.argv[3])if len(sys.argv)>3 else 14
clock=monotonic()
for n in range(1,stop+1):
 x=Qf(int(n==1));R=nth(E,n)
 b=[-R[j]-qf(X0[j][FF[0]])*x for j in RR]
 v=list((V*M([[k]for k in b])).entries())
 W=[Qf(0)]*len(J);W[FF[0]]=x
 for i,v0 in zip(CC,v):W[i]=v0
 W0=M([[v]for v in W]);T=list((K*W0).entries())
 bad=sum(y+z!=0 for y,z in zip(T,R))
 if bad:
  print('obstruction at order',n,'bad',bad,flush=True)
  break
 for (i,a,k),w in zip(J,W):E[i][a][k]+=QP([0]*n+[w])
 C.append(list(map(str,W)))
 h=max(max(abs(int(x.numerator)).bit_length(),int(x.denominator).bit_length())for x in W)
 print('exact',n,h,'bits, time',monotonic()-clock,flush=True)
P=p/'verify_F520_generic_fixed_anchor_exact_jets.json'
P.write_text(json.dumps(dict(palette=list(map(str,S['T'])),modular_minor_prime=q,rows=RR,free=J[FF[0]],all_coefficients=C,first_obstruction=n if bad else None),indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
