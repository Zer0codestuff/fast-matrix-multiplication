"""Resumable exact rational data on a four-parameter physical chart."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import json,sys
p=Path(__file__).parent
k=p.parent/'f435-replay'/'scout_F436_formal_6axis_locality.py'
src=k.read_text().split('center=(2,2,2)')[0]
src=src.replace(' assert [sum(a[0][i]*a[1][j]*a[2][k]for a in W)for i,j,k in product(I,repeat=3)]==A','')
H=globals().copy();H['__file__']=str(k);exec(compile(src,str(k),'exec'),H)
D=int(sys.argv[1])if len(sys.argv)>1 else 8
out=p/'F441_four_samples.jsonl'
C={}
if out.exists():
 for z in out.read_text().splitlines():
  q=json.loads(z);C[tuple(q['u'])]=q
base=p.parent/'f440-replay'/'F440_three_u_samples.jsonl'
for z in base.read_text().splitlines():
 q=json.loads(z);q['u'].append(0);C[tuple(q['u'])]=q
n=0
for d in range(D+1):
 for a in range(d+1):
  for b in range(d-a+1):
   for c in range(d-a-b+1):
    u=(a,b,c,d-a-b-c)
    if u in C:continue
    t=tuple(2*z for z in u[:3])
    r=(1,1+2*u[3],1)
    J,V,R=H['pt'](t,r)
    if V is None:
     print('failed',u,J['status'],J['level'],flush=True)
     continue
    h=dict(u=u,t=t,r=r,slots=V,depth=J['level'])
    with out.open('a')as f:f.write(json.dumps(h,separators=(',',':'),default=str)+'\n')
    n+=1
    if n%10==0 or d<3:print('done',u,'n',n,'depth',J['level'],flush=True)
print('complete new',n,flush=True)
