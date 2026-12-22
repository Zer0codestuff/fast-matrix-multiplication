"""Recognize an exact algebraic 2-adic witness for one nondegenerate exterior core."""
from pathlib import Path
import json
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
from fractions import Fraction
from itertools import product
from math import gcd,lcm,prod
T=H['C0'];q=Z['q'];L=H['maps'](H['R'])
from collections import Counter
import random
rng=random.Random(437)
J=H['solve_system'](q,T,stop=4,forced_free={63,303,307,311})['free']
assert J=={63:0,303:0,307:1,311:0}
C=Counter();best=0
def content(f):
 den=lcm(*(x.denominator for x in f));g=gcd(*(int(x*den)for x in f))
 return Fraction(g,den)
grid=list(product(range(-5,6),repeat=3))
rng.shuffle(grid)
grid=[(0,0,0)]+grid[:400]
for i,(a,b,c) in enumerate(grid):
 F={63:0,303:2*a,307:1+2*b,311:2*c}
 o=H['solve_system'](q,T,F,stop=96,forced_free=set(F))
 if o['status']!='exact rational':C['reconstruction fail']+=1;continue
 A=o['slots']
 W=[[[sum(Fraction(g)*x for g,x in zip(U,s[a]))for U in L[a]]for a in range(3)]for s in A]
 D=[prod(map(content,s)).denominator for s in W]
 k=D.count(1);C[k]+=1
 if k>best:
  best=k
  print(i,F,k,D,flush=True)
 if k==17:
  assert [sum(prod(s[a][t[a]]for a in range(3))for s in W)for t in product(range(16),repeat=3)]==H['R']
  (p/'F437_integral_D1069_core17_hit.json').write_text(json.dumps(dict(gauge=F,ambient=W),indent=2,default=str)+'\n')
  break
print('tested',i+1,dict(C),flush=True)
