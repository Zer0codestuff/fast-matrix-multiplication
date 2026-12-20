"""Exact 21D quotient AC pivot determinant beyond the invariant B chart."""
from flint import fmpq as Q,fmpq_mat as M,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from itertools import product
import time,gzip,json

def det(A,C):
 A=[v[:]for v in A];n=len(A);g=C.constant(1);sig=1
 for k in range(n-1):
  cand=[(A[i][j].total_degree(),len(A[i][j].to_dict()),i,j)for i,j in product(range(k,n),repeat=2)if A[i][j]]
  if not cand:return C.constant(0)
  _,_,i,j=min(cand)
  if i!=k:A[i],A[k]=A[k],A[i];sig=-sig
  if j!=k:
   for v in A:v[j],v[k]=v[k],v[j]
   sig=-sig
  a=A[k][k]
  for i,j in product(range(k+1,n),repeat=2):A[i][j]=(a*A[i][j]-A[i][k]*A[k][j])//g
  g=a
 return sig*A[-1][-1]

def run():
 t=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);f=lambda X:[[list(map(Q,v))for v in U]for U in X];A0=f(J['A_directions']);C0=f(J['C_directions']);P=matdyad(A,C);I=J['pivot_rows'];PI=rows(P,I).inv()
 V=M([list(map(Q,v))for v in J['invariant_basis']]);S=J['invariant_row_pivots'];E=sorted(set(range(n))-set(S));W=M([[int(i==j)for j in E]for i in range(n)]);K=sorted(set(range(a*c))-set(I));PD=rows(P,K)
 L=W.transpose()*(M(n,n,[int(i==j)for i,j in product(range(n),repeat=2)])-V*rows(V,S).inv()*M([[int(i==j)for j in range(n)]for i in S]))
 assert not any((L*V).entries()) and L*W==M(len(E),len(E),[int(i==j)for i,j in product(range(len(E)),repeat=2)])
 Atoms=[matdyad(U,C)for U in A0]+[matdyad(A,U)for U in C0]+[matdyad(U,V)for U in A0 for V in C0];tags=[(i,)for i in range(len(A0)+len(C0))]+[(i,j+len(A0))for i in range(len(A0))for j in range(len(C0))]
 MQ=[];EQ=[]
 for X in Atoms:
  A1=PI*rows(X,I);Z=rows(X,K)-PD*A1
  assert not any((L*A1*V).entries()) and not any((Z*V).entries())
  MQ.append(L*A1*W);EQ.append(Z*W)
 nQ=len(E);D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(12)));G=D.gens();Z=D.constant(0)
 M0=[[D.constant(int(i==j))for j in range(nQ)]for i in range(nQ)];EG=[[Z for j in range(nQ)]for i in K]
 for I1,U,V in zip(tags,MQ,EQ,strict=True):
  x=G[I1[0]] if len(I1)==1 else G[I1[0]]*G[I1[1]]
  for i,j in product(range(nQ),repeat=2):
   if U[i,j]:M0[i][j]+=U[i,j]*x
  for i,j in product(range(len(K)),range(nQ)):
   if V[i,j]:EG[i][j]+=V[i,j]*x
 H=[[j for j in range(nQ)if M0[i][j]]for i in range(nQ)]
 def dfs(i):
  S={i};F=[i]
  while F:
   for j in H[F.pop()]:
    if j not in S:S.add(j);F.append(j)
  return S
 C0=[dfs(i)for i in range(nQ)];Bs={}
 for i in range(nQ):Bs.setdefault(tuple(j for j in sorted(C0[i])if i in C0[j]),None)
 print('SCC',sorted(map(len,Bs),reverse=True),'active residual rows',sum(any(V)for V in EG),time.perf_counter()-t,flush=True)
 jar=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'))
 pf=lambda P:D.from_dict({tuple(k[:-1]):Q(k[-1])for k in P})
 norm=lambda w:w/w.leading_coefficient()
 df=list(map(lambda P:norm(pf(P)),jar['conditional_den_factors']));O=[]
 dump=lambda w:[[*(int(i)for i in e),str(v)]for e,v in sorted(w.to_dict().items())]
 for IX in Bs:
  d=det([[M0[i][j]for j in IX]for i in IX],D);assert d
  fs=[dict(factor=dump(f),regular_exception=norm(f)not in df,exp=e)for f,e in d.factor()[1]]
  O.append(dict(block=IX,factors=fs));print(IX,len(d.to_dict()),[(len(r['factor']),r['regular_exception'],r['exp'])for r in fs],time.perf_counter()-t,flush=True)
 out=dict(source=J['source'],dim_quotient=nQ,pivot_blocks=O,quotient_matrix=[[dump(w)for w in V]for V in M0],residual_matrix=[[dump(w)for w in V]for V in EG if any(V)],scope='Full AC dyad pivot determinant reduces to invariant 53×53 and quotient 21×21. The appended residual rows may repair quotient singularities; hence new pivot factors alone are not new rank-loss loci.')
 raw=json.dumps(out,separators=(',',':'),default=int)
 with gzip.open('F473-ORLY74-QUOTIENT-DYAD-PIVOT-POLES.json.gz','wt')as f:f.write(raw)
if __name__=='__main__':run()
