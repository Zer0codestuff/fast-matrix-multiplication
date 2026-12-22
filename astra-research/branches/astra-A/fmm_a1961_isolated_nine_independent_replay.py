"""Second exact replay: rebuild contraction blocks, reverse pivot elimination,
rank-capacity checks, and syzygies for two off-quadric atoms."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1957_isolated_nine_C_factor_locus import packets
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1849_secant_four_completion_obstruction import basis

def reverse_schur(F):
 R=F.copy();v=[]
 while R.rows and R.cols:
  pivot=next(((i,j)for j in reversed(range(R.cols))for i in reversed(range(R.rows))
              if R[i,j].is_number and R[i,j]),None)
  if pivot is None:break
  i,j=pivot;t=R[i,j];v.append(str(t))
  Y=[x for x in range(R.rows)if x!=i];Z=[x for x in range(R.cols)if x!=j]
  R=(R.extract(Y,Z)-R.extract(Y,[j])*R.extract([i],Z)/t).applyfunc(sp.expand)
 return R,v

def equations(F,rank):
 U,V=reverse_schur(F);r=rank-len(V)+1
 if r<=0:return [sp.Integer(1)],V
 return [D for J,I in it.product(it.combinations(range(U.rows),r),it.combinations(range(U.cols),r))
         if (D:=sp.expand(U.extract(J,I).det(method='domain-ge')))],V

def independent_sector(T,a,b,g):
 H=[sp.Matrix(b,a,lambda j,i:sp.Rational(T.get((i,j,h),0)))for h in range(4)]
 t=sp.symbols('p q r');w=sp.Symbol('w');out=[]
 for pivot in range(4):
  n=iter(t);x,y,z,s=[1 if j==pivot else next(n)for j in range(4)]
  vals=(x,y,z,s);Q=x*(y+s)-z*s
  A,B,C=[H[j]-vals[j]*H[pivot]for j in range(4)if j!=pivot]
  O=sp.zeros(b,a)
  F=(-B).row_join(A).row_join(O).col_join((-C).row_join(O).row_join(A)).col_join(O.row_join(-C).row_join(B))
  Z,V=equations(F,7 if a==3 else 8)
  if a==3:
   I=sp.groebner(Z,*t)
   assert I.reduce(Q**3)[1]==0
   data='Q^3 contained'
  else:
   I=sp.groebner([*Z,w*Q-1],w,*t)
   L=(z,s)if g==0 else (z-x,y+s)
   assert all(I.reduce(sp.sympify(v))[1]==0 for v in L)
   data='on secant or Q=0'
  out.append([pivot,len(V),len(Z),data])
 return out

def independent_pairings(F):
 n,m=7,6;X=F.T.nullspace();Y=F.nullspace()
 def a0(L,H):
  P=sp.Matrix([u.T.tolist()[0][j:j+H]for u in L for j in (0,H)])
  return sp.Matrix.hstack(*P.nullspace())
 U=a0(X,n);V=a0(Y,m);assert(U.cols,V.cols)==(4,5)
 R=F.columnspace();P=sp.Matrix.hstack(*R);D=P.gauss_jordan_solve(F)[0]
 assert P*D==F
 R1=[]
 for r in range(2):
  Ur=sp.zeros(2*n,4);Ur[n*r:n*(r+1),:]=U
  Q=P.gauss_jordan_solve(Ur)[0]
  # Find a preimage of a column factor. Set free values to zero,
  # since any selected row vector is in row(F).
  S,pars=D.gauss_jordan_solve(Q)
  S=S.subs(dict.fromkeys(pars,0));assert F*S==Ur
  for s in range(2):
   Vs=sp.zeros(2*m,5);Vs[m*s:m*(s+1),:]=V
   R1.append(Vs.T*S)
 x=sp.Matrix(sp.symbols('x:4'));y=sp.Matrix(sp.symbols('y:5'))
 return [sp.expand((y.T*N*x)[0])for N in R1],x,y

def main():
 P=list(packets());R=[]
 N=[compact(tensor([f for T in x[-1]for f in T if all(f)]))[0]for x in P]
 eq=json.load(open('FMM-A1957-isolated-nine-C-factor-locus-result.json'))
 for j,d in enumerate(eq['equivalence']):
  k=0 if j<3 else 3
  X={tuple(d['permutations'][g][u[g]]for g in range(3)):z*sp.prod(d['signs'][g][d['permutations'][g][u[g]]]for g in range(3))for u,z in N[j].items()}
  assert X==N[k]
 for g,node in enumerate(eq['loci']):
  S=[];W=[sp.zeros(7,6)for i in range(4)];o=l=0
  for h,block in enumerate(node['sectors']):
   T={(i,j,k):sp.Rational(v)for i,j,k,v in block['T']};a,b=block['a'],block['b']
   S.append(independent_sector(T,a,b,g))
   for (i,j,k),v in T.items():W[k][o+i,l+j]=v
   o+=a;l+=b
  A,B,C,D=([W[0],W[2],W[3],W[1]+W[3]]if g==0 else [W[2],W[0]-W[2],W[1]+W[3],-W[1]])
  F=A.row_join(B).col_join(C.row_join(D));assert F.rank()==11
  z,x,y=independent_pairings(F)
  raw_vec=[(x[0],x[3],x[1],x[2]-x[3]),(x[0]-x[1],x[2],x[0],x[3])][g]
  L=sp.Matrix(raw_vec).jacobian(x);assert abs(L.det())==1
  u=sp.Matrix(sp.symbols('u:4'));a=L.inv()*u
  Wz=[sp.expand(v.subs(dict(zip(x,a)),simultaneous=True))for v in z]
  assert all(not (q.free_symbols&set(u[2:] if j in (0,2) else u[:2]))for j,q in enumerate(Wz))
  off=sp.Matrix([sp.diff(Wz[1],v)for v in u[2:]]+[sp.diff(Wz[2],v)for v in u[:2]]).jacobian(y)
  assert off.rank()==4
  L,t,s=basis(B,C,7);M,v,w=basis(B.T,C.T,6)
  assert (t,s)==(v,w) and t+s==5 and (B+C).rank()==5
  P,Q=[L.inv()*X*M.inv().T for X in (A,D)]
  assert [P[5:,:].rank(),Q[5:,:].rank(),P[5:,:].row_join(Q[5:,:]).rank()]==[1,1,2]
  H=[range(t),range(t,t+s)];tests=[]
  for mode in ('four','A6-extra0','A6-extra1','B6-extra0','B6-extra1'):
   rank=4 if mode=='four' else 3
   if mode=='four':mask=set(it.product(H[0],H[0]))|set(it.product(H[1],H[1]))
   else:
    i=int(mode[-1]);mask=set(it.product(H[1-i],H[1-i]))
    mask|=set(it.product(range(7),H[i]))if mode[0]=='A'else set(it.product(H[i],range(6)))
   X,Y=P.copy(),Q.copy()
   for i,j in mask:X[i,j]=sp.Symbol('p%d_%d'%(i,j));Y[i,j]=sp.Symbol('q%d_%d'%(i,j))
   E,V=equations(X.row_join(Y),rank);F,W0=equations(X.col_join(Y).T,rank)
   assert list(sp.groebner([*E,*F],*sorted(X.free_symbols|Y.free_symbols,key=str)))==[1]
   tests.append([mode,V,W0,len(E),len(F)])
  O=dict(I=node['I'],loci_replayed=S,off_pairing_rank=off.rank(),pairings=list(map(str,Wz)),masks=tests)
  print(O,flush=True);R.append(O)
 with Path('FMM-A1961-isolated-nine-independent-replay-result.json').open('x')as file:
  json.dump(dict(equivalence_checked=6,results=R),file,indent=2)
if __name__=='__main__':main()
