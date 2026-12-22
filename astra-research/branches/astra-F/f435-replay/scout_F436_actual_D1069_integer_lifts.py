"""Recognize an exact algebraic 2-adic witness for one nondegenerate exterior core."""
from pathlib import Path
import json
from fractions import Fraction
p=Path(__file__).parent
D=p/'scout_F435_nondegenerate_core17.py'
Z=globals().copy();Z['__file__']=str(D);Z['__name__']='basis'
exec(compile(D.read_text().split("if __name__=='__main__':")[0],str(D),'exec'),Z)
qf=p.parent/'f428-replay'/'scout_F428_rank17_padic_reconstruct.py'
src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('def solve_system(terms,X,fixed_free=None,stop=48):','def solve_system(terms,X,fixed_free=None,stop=48,forced_free=None):')
src=src.replace(" for j,c in enumerate(J0):\n  if j in prim:continue"," for j in sorted(range(len(J0)),key=lambda i:(i in (forced_free or ()),i)):\n  c=J0[j]\n  if j in prim:continue")
src=src.replace('return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free)','return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free,raw_lift=Y,modulus=M)')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,Z))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,Z))')
src=src.replace('bit(((u-v)//M%2 for u,v in zip(X,Z)))','bit((q2mod(Fraction(u-v)/M,2) for u,v in zip(X,Z)))')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,ra(unflatten(Y))))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,ra(unflatten(Y))))')
H=Z['H'].copy();H['__file__']=str(qf);exec(compile(src,str(qf),'exec'),H)
B=[]
T=H['C0']
for u in [63,6,14,15,52,102,254]:
 F={303,307,311,u}
 o=H['solve_system'](Z['q'],T,stop=180,forced_free=F)
 print(u,{k:v for k,v in o.items()if k not in ('raw_lift','slots','modulus')},flush=True)
 if o['status']=='exact rational':
  A=o['slots'];L=H['maps'](H['R'])
  W=[[[sum(Fraction(g)*x for g,x in zip(U,s[a]))for U in L[a]]for a in range(3)]for s in A]
  from itertools import product
  from math import prod
  assert [sum(prod(s[a][t[a]]for a in range(3))for s in W)for t in product(range(16),repeat=3)]==H['R']
  good=[all(prod(q).denominator==1 for q in product(*s))for s in W]
  print('full 4096 exact, integral atoms',sum(good),'with denominators',sorted(set(v.denominator for s in W for a in s for v in a)),flush=True)
  B.append(dict(gauge=u,coords=A,ambient=W,integral_atoms=good))
  if all(good):break
(p/'scout_F436_actual_D1069_integer_lifts.json').write_text(json.dumps(B,indent=2,default=str)+'\n')
