"""Rank-nine would allow all three rank-one slices as basis terms; rank-six shifted core obeys adjugate commutation."""
from pathlib import Path
from itertools import product,combinations
import json
from sympy import Matrix,expand,groebner,symbols,Poly
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
D=json.loads(Path('C-FMM-650-Ballard-case118-rank1-locus.json').read_text())['118'][0]
T=reconstruction({'dims':[len(z) for z in D['coordinates']],'coords':D['coordinates'],'mode':0,'ids':D['ids']});ii=[0,1,3,5];rr=[2,4,6];v=symbols('a:12');U=[T[i]+sum((v[3*j+k]*T[r] for k,r in enumerate(rr)),Matrix.zeros(6,6)) for j,i in enumerate(ii)]
B=symbols('b:3');z0=symbols('z0');O={}
branches={'A':{v[0]:1+z0,v[3]:-z0,v[6]:0,v[9]:0},'B':{v[2]:-1+z0,v[5]:-z0,v[8]:-1,v[11]:0},'C':{v[0]:0,v[3]:1,v[6]:0,v[9]:0,v[1]:0,v[4]:0,v[7]:0,v[10]:1}}
seeds=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1),(1,2,-1,2),(2,1,-1,0),(1,1,1,1)]
U0={}
for h in seeds:
 S=sum((x*T[j] for x,j in zip(h,ii)),Matrix.zeros(6,6))+sum((x*T[j] for x,j in zip(B,rr)),Matrix.zeros(6,6));U0[h]=S.adjugate(method='domain-ge')
for k,M0 in branches.items():
 import sys
 if len(sys.argv)>1 and k not in sys.argv[1:]:continue
 es0=[];after=[];vr=[x for x in v if x not in M0]+([z0] if k!='C' else []);U1=[m.subs(M0,simultaneous=True) for m in U];O[k]={'basis':[0]}
 for h in seeds:
  Subs={B[z]:sum(h[j]*v[3*j+z] for j in range(4)).subs(M0,simultaneous=True) for z in range(3)};A=U0[h].applyfunc(lambda x:expand(x.subs(Subs,simultaneous=True)));E=[]
  for i,j in combinations(range(4),2):
   MM=U1[i]*A*U1[j]-U1[j]*A*U1[i]
   for x in MM:
    y=expand(x)
    if not y:continue
    y=Poly(y,*vr,domain='QQ').monic().as_expr()
    if y not in E:E.append(y)
  es0.extend(list(map(str,E)));print(k,h,'eqs',len(E),flush=True)
  gg=groebner(after+E,*vr,domain='QQ',order='grevlex');after=list(gg);print(k,h,'basis',len(after),after if len(after)<8 else max(map(lambda x:len(str(x)),after)),flush=True)
  O[k]={'seeds':seeds[:seeds.index(h)+1],'equations':es0,'basis':list(map(str,after))}
  Path('C-FMM-654-Ballard-case118-shift-commutators-'+k+'.json').write_text(json.dumps(O[k],indent=2))
  if after==[1]:break
