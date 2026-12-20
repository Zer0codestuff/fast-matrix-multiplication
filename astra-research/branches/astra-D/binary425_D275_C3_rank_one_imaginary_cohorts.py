"""One redundant compact orbit implies a one-dimensional imaginary palette."""
from binary425_D261_order3_tight_six_orbit_partial_SAT import action
from binary425_D243_order4_pure_orbit_SAT import CNF
from binary425_D240_order4_invariant_linear_obstruction import bits,T,DS
from itertools import product
from pathlib import Path
import sys,subprocess
def solve(rank,lim,m=-1):
 G,J,K,chk,dual=action();X=CNF();n=7
 H=[];selectors=[];basis=0 if rank==0 else 1 if rank==1 else 1|(1<<4)
 for t in range(n):
  u=[[X.fresh()for _ in range(d)]for d in DS]
  for a in u:X.add(*a)
  O=[[[X.sum([u[h][j]for j in bits(z)])for z in J[k][h]]for h in range(3)]for k in range(3)]
  # Pick minimum representative of the moved A vector; absolute norm
  # decompositions are unchanged by selection and the zero case is free.
  X.le(O[0][0][:4],O[1][0][:4]);X.le(O[0][0][:4],O[2][0][:4])
  if t and t!=m:X.le(H[-1][0][0][:4],O[0][0][:4])
  H.append(O);b=X.zero if not rank else (X.fresh() if m<0 else (X.one if t<m else X.zero));selectors.append(b)
  if rank==1:
   D=[[X.sum([X.and_(O[k][0][2+i],O[k][2][4*(2+j)+1])for k in range(3)])for j in range(3)]for i in range(2)]
   for j in (1,2):
    X.add(-b,-D[1][j])
    X.add(-b,-D[1][0],-D[0][j])
  for i,j in product(range(2),range(3)):
   Q=[X.and_(O[k][0][i],O[k][2][4*(2+j)+1])for k in range(3)]
   if basis>>(3*i+j)&1:Q.append(b)
   X.xor_(Q,0)
 if rank:X.add(*selectors)
 B0=[2,3,4,7,8,9]
 for k in B0:X.xor_([X.and_(selectors[t],H[t][0][1][k])for t in range(n)],0)
 for z in chk:
  i,r=divmod(z,200);j,k0=divmod(r,20)
  W=[X.and_(a[i],b[j],c[k0])for T0 in H for a,b,c in T0]
  X.xor_(W,(T>>z)&1)
 p=Path(f'binary425-D275-C3-seven-triplets-imaginary-rank{rank}-cohort{m}.xcnf');X.write(p)
 print('built',p,X.N,len(X.cnf),len(X.xor),len(chk),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  v=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(p)],stdout=f,stderr=f)
 print('STATUS',rank,m,v.returncode,flush=True)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
