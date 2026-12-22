"""Resumable native rational calibration, four to six independently moving parameters."""
from pathlib import Path
from itertools import product
import json,sys
p=Path(__file__).parent
k=p.parent/'f435-replay'/'scout_F436_formal_6axis_locality.py'
src=k.read_text().split('center=(2,2,2)')[0]
src=src.replace(' assert [sum(a[0][i]*a[1][j]*a[2][k]for a in W)for i,j,k in product(I,repeat=3)]==A','')
H=globals().copy();H['__file__']=str(k);exec(compile(src,str(k),'exec'),H)
D=int(sys.argv[1])if len(sys.argv)>1 else 8
R=int(sys.argv[2])if len(sys.argv)>2 else 6
assert R in (5,6)
out=p/('F448_six_extra_samples.jsonl'if R==6 else 'F444_six_samples.jsonl')
C={}
for fn in [p.parent/'f440-replay'/'F440_three_u_samples.jsonl',p/'F441_four_samples.jsonl',p/'F444_six_samples.jsonl',out]:
 if not fn.exists():continue
 for z in fn.read_text().splitlines():
  q=json.loads(z);q['u']+=[0]*(6-len(q['u']));C[tuple(q['u'])]=q
n=0
def simplex(s,d):
 if d==1:yield (s,);return
 for a in range(s+1):
  for z in simplex(s-a,d-1):yield (a,)+z
for d in range(D+1):
 for u0 in simplex(d,R):
  u=u0+(0,)*(6-R)
  if u in C or (R==6 and not u[-1]):continue
  t=tuple(2*z for z in u[:3])
  r=(1+2*u[4],1+2*u[3],1+2*u[5])
  J,V,_=H['pt'](t,r)
  if V is None:
   print('failed',u,J['status'],J['level'],flush=True)
   continue
  h=dict(u=u,t=t,r=r,slots=V,depth=J['level'])
  with out.open('a')as f:f.write(json.dumps(h,separators=(',',':'),default=str)+'\n')
  n+=1
  if n%25==0 or d<3:print('done',u,'n',n,'depth',J['level'],flush=True)
print('complete new',n,flush=True)
