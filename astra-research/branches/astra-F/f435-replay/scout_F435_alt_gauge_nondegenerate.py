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
B=[]
for t0,r0 in [((2,2,2),(1,1,1)),((2,2,2),(1,-1,1)),((2,2,2),(1,1,-1)),((2,2,-2),(1,1,1)),((2,4,2),(1,1,1)),((0,2,0),(1,1,1)),((2,0,2),(3,1,3))]:
 T=Z['res'](t0,r0,Z['U'])
 C=[]
 for u in [63,6,14,15,52,102,254]:
  F={303,307,311,u}
  o=H['solve_system'](Z['q'],T,stop=160,forced_free=F)
  r={k:v for k,v in o.items()if k not in ('raw_lift','slots','modulus')}
  print(t0,r0,u,r,flush=True)
  if o['status']=='exact rational':
   C.append(o);break
 B.append(dict(diagonal=t0,slopes=r0,solutions=C))
(p/'scout_F435_alt_gauge_nondegenerate.json').write_text(json.dumps(B,indent=2,default=str)+'\n')
