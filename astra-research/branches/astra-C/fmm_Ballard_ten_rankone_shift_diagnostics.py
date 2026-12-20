"""Simultaneous rank-one exchange: sparse shift cores and necessary flattening kernels."""
from pathlib import Path
from itertools import product,combinations
import json
from sympy import Matrix,expand,groebner,symbols,sympify
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
D=[json.loads(Path(f'C-FMM-659-Ballard-rankone-loci-mode-{m}.json').read_text()) for m in range(3)]
O={}
for mm,F in enumerate(D):
 for kk,array in F.items():
  Z=array[0]
  if not Z['rank_span']:continue
  C=Z['coordinates'];dims=[len(C[(mm+j)%3]) for j in range(3)];d,b,c=dims;T=reconstruction({'dims':dims,'coords':C,'mode':mm,'ids':Z['ids']});var=symbols('a:'+str(d));K=[]
  for ch in Z['charts']:
   j=ch['j'];S={k:int(i==j) for i,k in enumerate(var[:j+1])}
   for zz in ch['strata']:
    if zz['tags']!='linear':continue
    V=Matrix([sympify(zz['subs'].get(str(k),S.get(k,k))) for k in var]);vs=[symbols(q) for q in zz['vars']]
    K.append(V.subs({v:0 for v in vs}));K.extend(V.diff(x) for x in vs)
  LP=Matrix.hstack(*K);P0=LP.columnspace();P1=Matrix.hstack(*P0,*[Matrix.eye(d)[:,i] for i in range(d)]).columnspace();a=len(P0);cap=9-a
  def slice(x):return sum((z*q for z,q in zip(x,T)),Matrix.zeros(b,c))
  ZZ=[slice(x) for x in P1[:a]];assert all(U.rank()==1 for U in ZZ);QQ=[slice(x) for x in P1[a:]]
  B=[];C0=[]
  for U in ZZ:
   i,j=next((i,j) for i,j in product(range(b),range(c)) if U[i,j]);B.append(U[:,j]);C0.append(U[i,:].T/U[i,j])
  LB=Matrix.hstack(*B);RC=Matrix.hstack(*C0)
  V=Matrix.hstack(*LB.T.nullspace()).T;W=Matrix.hstack(*RC.T.nullspace())
  # Kernel surviving the quotiented flattening.
  nR=Matrix.vstack(*[V*Q for Q in QQ]).nullspace();nL=Matrix.hstack(*[Q*W for Q in QQ]).T.nullspace()
  data={'axes':[list(map(str,k)) for k in P1], 'rank1_count':a,'core_dimensions':[d-a,b,c],'target':cap,'left_kernel_ub':len(nL),'right_kernel_ub':len(nR),'left_rank_shifts':LB.rank(),'right_rank_shifts':RC.rank(),'core':[str(z) for z in QQ],'rankone_matrices':[str(z) for z in ZZ]}
  for nm,NS,P0_,G0,Qt in [('left',nL,RC,LB,[Q.T for Q in QQ]),('right',nR,LB,RC,QQ)]:
   if not NS or P0_.rank()!=a:continue
   Tx=Matrix.hstack(*P0_.columnspace(),*Matrix.eye(P0_.rows).columnspace()).columnspace()
   Pi=Matrix.hstack(*Tx).inv()[:a,:];N=Matrix.hstack(*NS)
   rows={j:[str((Pi*Q*N)[j,:]) for Q in Qt] for j in range(a)}
   side={'kernel':str(N),'shift_forms':str(G0.T*N),'fixed_equations':rows}
   data[nm]=side
  print(kk,mm,'dims',data['core_dimensions'],'target',cap,'kerL,R',len(nL),len(nR),'shifts',LB.rank(),RC.rank(),flush=True)
  O[f'{kk}:{mm}']=data
Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').write_text(json.dumps(O,indent=2))
