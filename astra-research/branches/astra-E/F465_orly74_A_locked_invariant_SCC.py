"""Sparse matrix SCC and parameter ledger for the exact 53-dimensional invariant system."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
import gzip,json,itertools
J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);f=lambda X:[[list(map(Q,v))for v in U]for U in X];A0=f(J['A_directions']);C0=f(J['C_directions']);P=matdyad(A,C);I=J['pivot_rows'];PI=rows(P,I).inv();B0=M(B)
V0=M([list(map(Q,v))for v in J['invariant_basis']]);S=J['invariant_row_pivots'];L0=rows(V0,S).inv();L1=L0*rows(PI,S)
Atoms=[matdyad(U,C)for U in A0]+[matdyad(A,U)for U in C0]+[matdyad(U,V)for U in A0 for V in C0];W=[L1*rows(X,I)*V0 for X in Atoms];Y=L0*rows(B0,S);tags=[(i,)for i in range(len(A0)+len(C0))]+[(i,j+len(A0))for i in range(len(A0))for j in range(len(C0))];nI=V0.ncols()
G=[set()for i in range(nI)];maps=[]
for m,U in zip(tags,W,strict=True):
 R=[]
 for i,v in enumerate(U.tolist()):
  for j,w in enumerate(v):
   if w:R.append([i,j,str(w)]);G[j].add(i)
 maps.append([m,R])
def dfs(i):
 seen={i};F=[i]
 while F:
  for j in G[F.pop()]:
   if j not in seen:seen.add(j);F.append(j)
 return seen
H=[dfs(i)for i in range(nI)];K=[];P=set()
for i in range(nI):
 if i in P:continue
 Z=[j for j in H[i]if i in H[j]];K.append(sorted(Z));P.update(Z)
print('SCC',sorted(map(len,K),reverse=True),flush=True)
out=dict(source=J['source'],invariant_rank=nI,atoms=maps,baseline_B=[[str(w)for w in v]for v in Y.tolist()],SCC=K,inv_basis=J['invariant_basis'],input_vars=len(A0)+len(C0),rows_original=n)
open('F465-ORLY74-A-LOCKED-COMPRESSED-ATOM-LEDGER.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
