"""Nonlinear one-parameter formal replay in the rank32 rectangular MM coefficient chart."""
from binary425_D116_alphaevolve_jacobian_orbit import J_cols,gauges,Z,D,S
from pathlib import Path
import itertools,json,time,math,sys
from flint import nmod_mat
import numpy as np
Q0=Path('binary425-D117-alphaevolve-exact-transverse-tangent.json')
K=json.loads(Q0.read_bytes());R=K['primitive_Q_basis'];n=len(R);assert n==6
N=[[0]*1216 for i in R]
for v,val in zip(N,R):
 for j,x in val:v[j]=x
def pivot_cols(B):
 R,k=B.rref()
 return [next(j for j in range(R.ncols())if R[i,j]) for i in range(k)]
def factors(v):
 return [np.array([v[i*38+S[a]:i*38+S[a+1]]for i in range(32)],dtype=np.int64)for a in range(3)]
def term(A,B,C):
 return np.einsum('ra,rb,rc->abc',A,B,C,optimize=True).reshape(-1)
def rhs(V,k,p):
 out=np.zeros(1600,dtype=np.int64);k0=k-1
 for a in range(k0+1):
  for b in range(min(k-a,k0)+1):
   c=k-a-b
   if c>k0:continue
   out+=term(V[a][0],V[b][1],V[c][2])
 return out%p
def main():
 t=time.time();p=int(sys.argv[1])if len(sys.argv)>1 else 101;ord=int(sys.argv[2])if len(sys.argv)>2 else 8
 arg=sys.argv[3:]
 special=None
 if arg and ',' in arg[0]:
  special=list(map(int,arg[0].split(',')));assert len(special)==6 and any(special)
  NN=[sum(c*v[j]for c,v in zip(special,N))for j in range(len(N[0]))]
  take=[0]
  filename=f'binary425-D125-formal-curve-{"_".join(map(str,special))}-p{p}.json'
 else:
  take=list(map(int,arg)) if arg else list(range(6))
  filename=f'binary425-D118-formal-curve-p{p}.json'
 Q=list(J_cols());GP=set(K['gauge_pivot_coordinates']);I=[j for j in range(1216) if j not in GP];assert len(I)==1110
 if p!=101 and Path('binary425-D118-formal-curve-p101.json').exists():
  Y=json.loads(Path('binary425-D118-formal-curve-p101.json').read_bytes())
  E=Y['solve_equations'];V=Y['solve_variables']
 else:
  H=nmod_mat([Q[i]for i in I],p)
  E=pivot_cols(H)
  assert len(E)==1104
  L=[[Q[i][j] for i in I]for j in E]
  V=[I[i] for i in pivot_cols(nmod_mat(L,p))]
  assert len(V)==1104
 JV=nmod_mat([Q[i]for i in V],p)
 A=nmod_mat([[Q[i][j]for j in E]for i in V],p).inv()
 print('inverse made t',time.time()-t,flush=True)
 start=[x%p for t0 in Z for g in t0 for x in g]
 out=[]
 for i in take:
  U=[start,[x%p for x in (NN if special is not None else N[i])]];F=[factors(u)for u in U];log=[]
  for s in range(2,ord+1):
   b=rhs(F,s,p);sol=nmod_mat([[int(-b[j]) for j in E]],p)*A
   chk=sol*JV
   diff=[(int(chk[0,j])+int(b[j]))%p for j in range(1600)]
   residual=sum(bool(x)for x in diff);log.append(residual)
   print('parameter',i,'order',s,'residual',residual,'t',round(time.time()-t,3),flush=True)
   if residual:break
   u=[0]*1216
   for k,j in enumerate(V):u[j]=int(sol[0,k])
   U.append(u);F.append(factors(u))
  out.append({'direction':i,'zero_through':len(U)-1,'residual_weights':log,'coefficient_tapes':U})
  Path(filename).write_text(json.dumps({'prime':p,'order':ord,'direction_weights':special,'directions':out,'gauge_constraints':sorted(GP),'solve_variables':V,'solve_equations':E},separators=(',',':'))+'\n')
if __name__=='__main__':main()
