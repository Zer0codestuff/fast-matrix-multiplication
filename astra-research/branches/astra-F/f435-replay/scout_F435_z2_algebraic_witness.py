"""Recognize an exact algebraic 2-adic witness for one nondegenerate exterior core."""
from pathlib import Path
import json
p=Path(__file__).parent
D=p/'scout_F435_nondegenerate_core17.py'
Z=globals().copy();Z['__file__']=str(D);Z['__name__']='basis'
exec(compile(D.read_text().split("if __name__=='__main__':")[0],str(D),'exec'),Z)
qf=p.parent/'f428-replay'/'scout_F428_rank17_padic_reconstruct.py'
src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free)','return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free,raw_lift=Y,modulus=M)')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,Z))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,Z))')
src=src.replace('bit(((u-v)//M%2 for u,v in zip(X,Z)))','bit((q2mod(Fraction(u-v)/M,2) for u,v in zip(X,Z)))')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,ra(unflatten(Y))))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,ra(unflatten(Y))))')
H=Z['H'].copy();H['__file__']=str(qf);exec(compile(src,str(qf),'exec'),H)
L=p.parent/'f434-replay'/'scout_F434_fourth_algebraic_relation.py'
V={'Q':Z['Q']};exec(compile('def lll'+L.read_text().split('def lll')[1].split('J=solver')[0],str(L),'exec'),V)
t0=(2,2,2);r0=(1,1,1)
T=Z['res'](t0,r0,Z['U'])
o=H['solve_system'](Z['q'],T,stop=512)
print({k:v for k,v in o.items()if k not in ('raw_lift','slots','modulus')},flush=True)
(p/'scout_F435_nondegenerate_512_digits.json').write_text(json.dumps(o,indent=2,default=str)+'\n')
if o['status']=='exact rational':exit()
M=o['modulus'];A=o['raw_lift'];B=[]
for d in range(1,11):
 for i in [3,65,66,117,131,145,194,369,399]:
  x=A[i]
  z=V['modular_rel']([pow(x,j,M)for j in range(d+1)],M)[0]
  if z[-1] and max(map(abs,z))<=10**12:
   B.append((i,z))
   print(d,i,z,flush=True)
 if any(len(z)>2 for _,z in B):break
(p/'scout_F435_z2_algebraic_relations.json').write_text(json.dumps(B,indent=2)+'\n')
