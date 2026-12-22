"""Recompute E projections and evaluate the final rank budgets of all 13 terminal profiles."""
from pathlib import Path
import itertools as it,json
import sympy as sp
def rank_cap(d):
 a,b,c=sorted(d)
 if a==0:return 0
 if a==1:return b
 if a==2 and b==2:return 3 if c<=3 else 4
 return a*b
x,p,q,a,y,z,b,c,l,d=sp.symbols('x p q a y z b c l d')
U=x+p;V=q-p
E=sp.expand(x*y*(c+l)+p*(b-z)*(c+l+d)+(a-p)*(b-z-y)*c+q*z*d)
P={
'AB': (a,b,U*y*(c+l)+V*z*d-p*(y+z)*l),
'AC': (a,l,U*y*c+(V*z+p*b)*d),
'BC': (b,l,(U-a)*y*c-a*z*c+V*z*d)}
for label,(k,j,T)in P.items():assert sp.expand(E.subs({k:0,j:0})-T)==0
al,be,g=sp.symbols('alpha beta gamma')
M=sp.Matrix([[al,al,0],[0,-al-be,0],[0,0,be]])
assert sp.expand(M.det()+al*be*(al+be))==0
N=sp.diag(al,be,be);assert N.det()==al*be**2
# B=z and A selecting x=V=a=0,p=1, respectively (before X correction).
Rz=sp.Matrix([[-1,g,0],[0,-1,0],[0,0,1]])
Rp=sp.Matrix([[1,0,0],[0,-1,0],[0,1+g,1]])
assert Rz.det()==1 and Rp.det()==-1
# C-basis matrices for E double projections: confirm exact paired slice-space bases.
Z=json.loads(Path('FMM-A1720-small-crossing-marginal-types-result.json').read_text())
R=[]
for X in Z['open']:
 T=X['Z'];S=X['S'];k=X['bridge_directions'];e=[s[2]for s in T]
 if k:
    P_s=k if S==[1,1,1] and all(s[0]for s in T) else rank_cap(S)+k
 else:
    P_s=rank_cap([u+int(not s[0])for u,s in zip(S,T)])
 assert sum(u==1 for u in e)>=2
 E_min=3 if all(u==1 for u in e) or any(s[2]>1 and not s[0]for s in T) else 2
 assert P_s-1<E_min
 R.append(dict(Z=T,shape=X['shape'],S_correction_upper=P_s,E_pure_lower=E_min,minimum_total=25+E_min-P_s))
print('all profiles closed',len(R),R,flush=True)
with Path('FMM-A1721-four-crossing-terminal-budget-replay-result.json').open('x')as file:json.dump(dict(equations=list(P),cases=R),file,indent=2)
