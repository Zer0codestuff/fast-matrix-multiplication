"""Exploit the unique full-quotient rank-three compression component over Q."""
import itertools,json
from fractions import Fraction
import sympy as sp
F=json.load(open('FMM-A847-lowrank-locus-mod-rankone.json'))
P=next(q for q in F['results'][2]['components'] if sp.Matrix(F['rankone_span']).col_join(sp.Matrix(q)).rank()==11)
r=open('FMM-A841-ternary-atlas-free-rank13-input.txt').read().splitlines();d,e,f,n=map(int,r[0].split());T=[list(map(int,l.split()))for l in r[1:]]
def M(w):
 B=sp.zeros(d,e)
 for t in T:B+=sum(sp.Rational(a)*b for a,b in zip(w,t[d+e:]))*sp.Matrix(t[:d])*sp.Matrix([t[d:d+e]])
 return B
U=sp.Matrix.hstack(*[M(w)for w in P]).columnspace();V0=sp.Matrix.hstack(*U)
assert V0.cols==3
N=sp.Matrix.hstack(*V0.T.nullspace()).T
E0=sp.Matrix.hstack(*[(N*M([int(i==k)for i in range(f)])).reshape(N.rows*e,1)for k in range(f)])
K=[list(v)for v in E0.nullspace()];assert len(K)==6,(len(K),K)
E=[];outside=[]
for L in F['results'][0]['components']:
 w=[sp.Rational(x)for x in L[0]]
 B=M(w);y=B.rowspace()[0];j=next(i for i,x in enumerate(y)if x);x=B[:,j]/y[j]
 if N*x!=sp.zeros(N.rows,1):E.append(w);outside.append((x,y))
assert len(E)==5
H=sp.Matrix(K+E);assert H.det()!=0 and sp.Matrix.hstack(V0,*[x for x,y in outside]).rank()==8
L=[]
for w in K:
 A=V0.gauss_jordan_solve(M(w))[0];assert A.shape==(3,8);L.append(A)
Q=sp.Matrix.vstack(*L)
W=Q.rowspace();V1=sp.Matrix.vstack(*W)
Lv=[V1.T.gauss_jordan_solve(M.T)[0].T for M in L]
assert Lv[0].shape==(3,len(W))
bb=3;aa=len(K);cc=len(W);assert aa==6
# B-axis Koszul flattening: row labelled (old A-index, one-wedge B index).
R=sp.zeros(aa*bb,3*cc)
pairs={(i,j):k for k,(i,j)in enumerate(itertools.combinations(range(3),2))}
for a,Y in enumerate(Lv):
 for i in range(3):
  for j in range(3):
   if i==j:continue
   p=pairs[tuple(sorted([i,j]))];c=(-1 if i>j else 1)
   for w in range(cc):R[a*3+i,p*cc+w]+=c*Y[j,w]
rank=R.rank();lb=max((rank+1)//2,aa,bb,cc)
print('split old packet into 5 independent outer products + inner',aa,bb,cc,'Koszul',rank,'rank lower',lb,'total lower',5+lb,flush=True)
# If W contraction dimension 8, its rank-eight criterion is an exact rank-one spanning test.
slice_corr=[sp.Matrix(aa,bb,lambda i,j:Lv[i][j,k])for k in range(cc)]
out=dict(rank_split_outer=5,original_compact_dimensions=[f,d,e],inner_dims=[aa,bb,cc],
         inner_koszul_rank=rank,lower_bound_inner=lb,lower_bound_original=5+lb,
         coefficient_basis=H.tolist(),inner_tensor=[Y.tolist()for Y in Lv],
         inner_vbasis=V0.tolist(),inner_wbasis=V1.tolist(),outer_pair_factors=[(list(x),list(y))for x,y in outside],
         dual_basis=H.inv().tolist(),w_slices=[Q.tolist()for Q in slice_corr])
with open('FMM-A848-rational-core-additive-split.json','x')as file:
 json.dump(out,file,indent=2,default=str);file.write('\n')
