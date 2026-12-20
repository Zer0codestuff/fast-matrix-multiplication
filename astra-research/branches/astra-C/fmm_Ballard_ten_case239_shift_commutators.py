"""Case239 two exact kernel charts after three rank-one slice exchanges, test rank-six cores."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['239:1']
R=list(map(s.sympify,C['rankone_matrices']));T=list(map(s.sympify,C['core']));u=s.symbols('u:4');v=s.symbols('v:4');a,t=s.symbols('a sat')
seeds=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1),(1,2,-1,2),(2,1,-1,0),(0,0,1,1),(2,3,5,7)]
O={}
for side in ('I','II'):
 if side=='I':
  W=[(T[i]+u[i]*R[1]+v[i]*R[2])[:,:6] for i in range(4)];vars=tuple((*u,*v));prev=[]
 else:
  W=[(T[i]+(a if i==2 else 0)*R[0]-(1 if i==3 else 0)*R[1]+v[i]*R[2])[:,[0,1,2,3,4,6]] for i in range(4)];vars=tuple((a,*v,t));prev=[1-t*a]
 raw=[]
 for h in seeds:
  S=sum((x*M for x,M in zip(h,W)),s.zeros(6,6));Adj=S.adjugate(method='domain-ge');es=[]
  for i,j in combinations(range(4),2):
   MM=W[i]*Adj*W[j]-W[j]*Adj*W[i]
   for e in MM:
    e=s.expand(e)
    if e:
     q=s.Poly(e,*vars,domain='QQ').monic().as_expr()
     if q not in es:es.append(q)
  raw.extend(list(map(str,es)));print(side,h,'equations',len(es),flush=True)
  gg=s.groebner(prev+es,*vars,domain='QQ',order='grevlex');prev=list(gg);print(side,h,'basis',len(prev),prev if len(prev)<12 else max(map(lambda x:len(str(x)),prev)),flush=True)
  O[side]={'seeds':seeds[:seeds.index(h)+1],'equations':raw,'basis':list(map(str,prev))}
  Path('C-FMM-661-Ballard-case239-shift-commutators.json').write_text(json.dumps(O,indent=2))
  if prev==[1]:break
