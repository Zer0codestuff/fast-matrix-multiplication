"""Generate exact coefficient interpolation candidates for the x=-1 middle slice."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,isqrt,lcm
from hashlib import sha256
from flint import fmpz,fmpz_mat,fmpz_poly
import json,sys
p=Path(__file__).parent
P=p/'scout_F484_middle_same_colour_flag_hensel.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nif len(sys.argv)>4')[0],str(P),'exec'),H)
P=p/'scout_F473_odd_prime_algebraic_core_shapes.py'
raw=P.read_text();i=raw.index('def short');j=raw.index('Y=[]',i);exec(raw[i:j])
pin=p/'scout_F484_middle_same_colour_flag_hensel_p7_d125.json'
Z=json.loads(pin.read_text())[0]['result']
def sf(a):
 if not a:return 0
 return (-1 if a<0 else 1)*__import__('math').prod(int(v)for v,k in fmpz(abs(a)).factor()if k%2)
D=[]
for v in Z['raw']:
 z=rel(int(v),int(Z['modulus']),dmax=2,bits=60);assert z,z
 if len(z)==2:D.append(0)
 else:
  r=sf(z[1]**2-4*z[0]*z[2]);assert r in (-6,78)
  D.append(1 if r==-6 else 2)
p0=H['p0'];t=H['t'];group=H['G'][0]
def sqrt(q,m):
 u=int(q.numerator)*pow(int(q.denominator),-1,m)%m
 assert u%p0==1,(q,u)
 x=1;n=p0
 while n<m:
  delta=((u-x*x)//n)*pow(2*x,-1,p0)%p0
  x+=n*delta;n*=p0
 assert n==m and (x*x-u)%m==0
 return x
def conjectured_fields(x,y):
 A=(-x)*(1-x)*(1-y)/4
 B=(-y)*(1-x)*(1-y)/4
 return [Q(1),A,B]
n=int(sys.argv[3])if len(sys.argv)>3 else 14
grid=[]
for k in range(1,1+n):
 for s in (k,-k):
  x=Q(-1);y=Q(-1+7*s)
  _,a,b=conjectured_fields(x,y)
  if len({1,sf(a.numerator*a.denominator),sf(b.numerator*b.denominator)})!=3:continue
  grid.append((x,y))
if len(sys.argv)>4:
 k0=int(sys.argv[4])
 grid0=grid[:];grid=[]
 for x in [Q(-1+7*k0)]:
  for _,y in grid0:
   if x==y or x*y==1:continue
   _,a,b=conjectured_fields(x,y)
   if len({1,sf(a.numerator*a.denominator),sf(b.numerator*b.denominator)})!=3:continue
   grid.append((x,y))
name=p/f'scout_F495_samples_p{p0}_d{H["depth"]}_x{sys.argv[4] if len(sys.argv)>4 else "base"}.json'
A=[]
for x,y in grid[:n]:
 R=H['scout'](t[:2]+(x,y)+t[4:],group)
 if 'raw' not in R:
  print('non-scout result',x,y,R.get('status'),flush=True);continue
 m=int(R['modulus']);root=[sqrt(v,m)for v in conjectured_fields(x,y)]
 F=[];missing=[]
 for i,(tag,z) in enumerate(zip(D,map(int,R['raw']))):
  if not tag:
   try:rr=[H['H']['rat'](z,m),Q(0)]
   except ValueError:rr=None
  else:rr=genrel(z,root[tag],m,2,bits=42)
  if rr is None:
   missing.append(i)
  F.append(rr)
 print(x,y,'missing',len(missing),'height',max((max(abs(v.numerator).bit_length(),v.denominator.bit_length())for u in F if u for v in u),default=0),flush=True)
 A.append(dict(x=x,y=y,guessed_square_root_labels=D,coords=F,missing=missing))
 name.write_text(json.dumps(A,default=str,separators=(',',':'))+'\n')
