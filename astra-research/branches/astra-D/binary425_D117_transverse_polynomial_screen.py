"""Exact/integer Taylor chart and modular higher-order screens for rank-32 rectangular matrix multiplication."""
from binary425_D116_alphaevolve_jacobian_orbit import J_cols,gauges,Z,D,S
from pathlib import Path
import itertools,json,time,math,sys
from flint import nmod_mat
import numpy as np
P=Path('binary425-D117-alphaevolve-exact-transverse-tangent.json')
K=json.loads(P.read_bytes());R=K['primitive_Q_basis'];n=len(R);assert n==6
N=[[0]*1216 for i in R]
for v,val in zip(N,R):
 for j,x in val:v[j]=x
N=[[[v[i*38+S[a]:i*38+S[a+1]]for a in range(3)]for i in range(32)]for v in N]
def term(A,B,C):
 return np.einsum('ra,rb,rc->abc',A,B,C,optimize=True).reshape(-1)
def tensors(p=None):
 F=[Z]+N
 dtype=np.int64 if max((abs(x).bit_length()for r in R for j,x in r),default=0)<=17 else object
 if p:F=[[[[x%p for x in h]for h in t]for t in V]for V in F];dtype=np.int64
 F=[[np.array([t[a]for t in u],dtype=dtype)for a in range(3)]for u in F]
 out=[]
 for d in (2,3):
  keys=list(itertools.combinations_with_replacement(range(1,n+1),d));V=[]
  for key in keys:
   z=np.zeros(1600,dtype=dtype)
   for i,j,k in set(itertools.permutations(key+(0,)*(3-d))):z+=term(F[i][0],F[j][1],F[k][2])
   if p:z%=p
   V.append(z.tolist())
  out.append((keys,V))
 return out
def echelon_rows(M,p):
 R,k=nmod_mat(M,p).rref();return [[int(R[i,j])for j in range(R.ncols())]for i in range(k)]
def reduce_rows(M,R,p):
 D=[next(j for j,x in enumerate(z)if x)for z in R]
 A=nmod_mat([[w[j]for j in D]for w in M],p)
 B=nmod_mat(R,p);C=nmod_mat(M,p)-A*B
 return [[int(C[i,j])for j in range(C.ncols())]for i in range(C.nrows())]
def main():
 t=time.time();p=int(sys.argv[1])if len(sys.argv)>1 else 101
 M=tensors(p);R=echelon_rows(list(J_cols()),p)
 Q=reduce_rows(M[0][1],R,p)
 # Row spaces dual to coefficient monomials; the independent equations have just 21 and 56 columns.
 h=echelon_rows(list(map(list,zip(*Q))),p)
 S=[echelon_rows(list(map(list,zip(*r))),p)for _,r in M]
 L={'prime':p,'quadratic_kuranishi_rank':len(h),'straight_line_quad_rank':len(S[0]),'straight_line_cube_rank':len(S[1]),'quadratic_kuranishi_equations':h,'straight_line_quadratic_eq':S[0],'straight_line_cubic_eq':S[1],'keys':[x for x,v in M],'seconds':time.time()-t}
 Path(f'binary425-D117-transverse-polynomial-mod{p}.json').write_text(json.dumps(L,indent=2)+'\n')
 print({k:v for k,v in L.items()if ('equations'not in k and '_eq'not in k) and k!='keys'},flush=True)
 for z in h:
  terms=[f'{x if x<=p//2 else x-p}*{key}'for x,key in zip(z,M[0][0])if x]
  print('+'.join(terms))
if __name__=='__main__':main()
