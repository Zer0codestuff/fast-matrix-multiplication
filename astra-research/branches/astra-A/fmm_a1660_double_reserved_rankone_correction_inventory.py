"""Look for rank-one correction patches covering the intersection away from native d."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import nmod_mat as M
p=1009
D=json.loads(Path('FMM-A1650-two-hyperplanes-reserved-core.json').read_text())
R=[]
for q in D:
 H={(i,j,k):sp.Rational(v)for i,j,k,v in q['tensor']}
 A=[sp.Matrix(7,8,lambda j,k:H.get((i,j,k),0))for i in range(6)]
 B=[M([[int(z.p)*pow(int(z.q),-1,p)%p for z in v]for v in X.tolist()],p)for X in A]
 slots=[]
 for k in range(1,7):
   for J in it.combinations(range(6),k):
    for eps in it.product([-1,1],repeat=k-1):
     f=[0]*6
     for i,v in zip(J,(1,*eps)):f[i]=v
     if sum((a*m for a,m in zip(f,B)),M(7,8,p)).rank()!=1:continue
     Y=sum((a*m for a,m in zip(f,A)),sp.zeros(7,8))
     if Y.rank()==1:slots.append(f)
 V=sp.Matrix(q['native_ray']).applyfunc(sp.Rational)
 X=sp.Matrix(slots)if slots else sp.zeros(0,6)
 print(q['h'],q['m'],'rank1 span',X.rank(),'ann d equal',X.rank()==5 and not any(X*V),'vals',X*V,'slices',slots,flush=True)
 R.append(dict(h=q['h'],m=q['m'],rankones=slots,rank=X.rank(),d=q['native_ray']))
with Path('FMM-A1660-double-reserved-rankone-correction-inventory.json').open('x')as file:json.dump(R,file,indent=2)
