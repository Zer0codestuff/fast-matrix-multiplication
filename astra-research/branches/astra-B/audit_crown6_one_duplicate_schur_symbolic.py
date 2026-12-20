"""One-pair rank-one deletion Schur pairing, using exact rational coordinates."""
from itertools import combinations
from pathlib import Path
from flint import fmpq_mat,nmod_mat,fmpq
import sympy as s
import json,time,sys
from audit_E35_crown_weight9_duplicate_uniform_rank import build,piv

def run(seed):
 l=6;g=l;N=2*l;P=list(combinations(range(5),2));Q=list(combinations(range(5),3))
 sign=lambda L:(-1)**sum(x>y for i,x in enumerate(L)for y in L[i+1:])
 C=[]
 for I in P:
  T=tuple(x for x in range(5)if x not in I)
  j=Q.index(T);a=sign(I+T)
  C.extend((j*N+k,a)for k in range(N))
 G,H,X=build(l,seed)
 F=[[a*q for q in G[j]]for j,a in C]
 assert all(F[i][j]==F[j][i]for i in range(len(F))for j in range(len(F)))
 co=piv(F);assert len(co)==101
 # Any independent column set of a symmetric matrix includes a full-rank principal submatrix.
 M=fmpq_mat([[F[i][j]for j in co]for i in co]);U=M.inv()
 a0=list(s.symbols('a0:6'));b0=list(s.symbols('b0:5'));Z=s.Matrix(a0+b0+[sum(a0)-sum(b0)])
 x0=s.Matrix(X);W=x0*Z
 A=sum([x0[:,j]for j in range(l)],s.zeros(5,1));B=sum([x0[:,j+l]for j in range(l)],s.zeros(5,1));X=x0[:,0];Y=x0[:,l]
 E=[X-A/g,Y+A/g,A+B]
 assert s.Matrix.hstack(*E).rank()==3
 # For every local-kernel combination of rank3, W_t columns are z.tensor(L(Pz).(Lambda²H)).
 T=[]
 for A0,B0 in combinations(E,2):
  H=[s.Matrix.hstack(W,A0,B0)[list(J),:].det()for J in Q]
  T.append([H[j//N]*a*Z[j%N]for i in co for j,a in [C[i]]])
 S=fmpq_mat([[1]])
 R=[]
 for i in range(3):
  B0=[]
  for j in range(i+1):
   if j<i:B0.append(R[j][i] if len(R[j])>i else None)
   else:B0.append(None)
  B0.extend([None]*(2-i));R.append(B0)
 # Use coordinates t0..t10, with t0 the coefficient transverse to local W4.
 F0=s.Matrix.hstack(X,Y,A,B);u=F0.T.nullspace()[0]
 h=(u.T*W)[0]
 print('seed',seed,'h',h,flush=True)
 mons=list(combinations(range(len(Z)),2))
 # Dense arithmetic over QQ: represent each phase in all 66 degree-two monomials.
 xs=a0+b0;D=sorted({m for z in sum(T,[])for m,w in s.Poly(z,*xs).terms()if w},reverse=True)
 B0=[]
 for q in T:
  X0=[s.Poly(z,*xs)for z in q]
  B0.append(fmpq_mat([[fmpq(str(R.coeff_monomial(m)))for m in D]for R in X0]))
 O={}
 for i in range(3):
  V=B0[i].transpose()*U
  for j in range(i,3):
   R0=V*B0[j];C0={}
   for t,p in enumerate(D):
    for k,q in enumerate(D):
     if not R0[t,k]:continue
     Y0=tuple(a+b for a,b in zip(p,q));C0[Y0]=C0.get(Y0,fmpq(0))+R0[t,k]
   Q0=s.Poly.from_dict({k:s.Rational(str(v))for k,v in C0.items()if v},xs).as_expr()
   f=s.factor(Q0);O[f'{i},{j}']=str(f);print(i,j,f,flush=True)
 Path(f'B-E35-CROWN6-DELETE-TERM-SCHUR-s{seed}.json').write_text(json.dumps(dict(seed=seed,principal=co,transverse=str(h),forms=O),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 129085)
