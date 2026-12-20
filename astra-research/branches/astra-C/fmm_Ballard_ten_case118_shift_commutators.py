"""Rank-nine would allow all three rank-one slices as basis terms; rank-six shifted core obeys adjugate commutation."""
from pathlib import Path
from itertools import product,combinations
import json
from sympy import Matrix,expand,groebner,symbols,Poly
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
D=json.loads(Path('C-FMM-650-Ballard-case118-rank1-locus.json').read_text())['118'][0]
T=reconstruction({'dims':[len(z) for z in D['coordinates']],'coords':D['coordinates'],'mode':0,'ids':D['ids']});ii=[0,1,3,5];rr=[2,4,6];v=symbols('a:12');U=[T[i]+sum((v[3*j+k]*T[r] for k,r in enumerate(rr)),Matrix.zeros(6,6)) for j,i in enumerate(ii)]
B=symbols('b:3');E=[];seeds=[(1,1,1,1),(1,2,-1,2),(2,1,-1,0),(1,1,0,0),(0,0,1,1),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
for h in seeds:
 S=sum((x*T[j] for x,j in zip(h,ii)),Matrix.zeros(6,6))+sum((x*T[j] for x,j in zip(B,rr)),Matrix.zeros(6,6));Adj=S.adjugate(method='domain-ge')
 Subs={B[k]:sum(h[j]*v[3*j+k] for j in range(4)) for k in range(3)};A=Adj.applyfunc(lambda x:expand(x.subs(Subs,simultaneous=True)))
 for i,j in combinations(range(4),2):
  M=U[i]*A*U[j]-U[j]*A*U[i]
  for x in M:
   y=expand(x)
   if not y:continue
   y=Poly(y,*v,domain='QQ').monic().as_expr()
   if y not in E:E.append(y)
 print(h,'eqs',len(E),flush=True)
 New=groebner(E,*v,domain='QQ',order='grevlex');N=list(New);print('basis',len(N),N if len(N)<15 else list(map(lambda x:len(str(x)),N)),flush=True)
 Path('C-FMM-653-Ballard-case118-shift-commutators.json').write_text(json.dumps({'seeds':seeds[:seeds.index(h)+1],'equations':list(map(str,E)),'basis':list(map(str,N))},indent=2))
 if N==[1]:break
 E=N
