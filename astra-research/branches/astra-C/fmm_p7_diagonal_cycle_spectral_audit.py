"""Exact rational-cyclotomic calculation of the two remaining normalized block spectra."""
from pathlib import Path
import sympy as s,json
w,z,l=s.symbols('w z l');Q=s.QQ.frac_field(z,l);g=s.Poly(w*w+w+1,w,domain=Q)
def n(x):
 a,b=s.fraction(s.cancel(x));a=s.Poly(a,w,domain=Q);b=s.Poly(b,w,domain=Q);return (a*b.invert(g)).rem(g).as_expr().expand()
R=[]
for i in (1,2):
 for j in (1,2):
  e1,e2=w**i,w**j;t1=n(w*(1-e1)/(1-e2));t2=n(((e2/w-1)*t1 + z*(1/w-e1))/(1-1/w));u1=n(e2/w*t1);u2=n(t2/w+(e2/w-1)*t1)
  A=n(t2/t1);B=n(z/t1);C=n(u2/(w*u1));D=n(z*w*e1/u1);
  rx=n((B-D)**2-A*(B-D)*(A-C)+B*(A-C)**2);F=l*l+A*l+B;G=l*l+C*l+D
  expect=[3*z*z*(z-1),0,0,-3*z*(z-1)][(i-1)*2+j-1];assert n(rx-expect)==0
  if i!=j:
   F0,G0=((l+w)*(l-z),(l+w*w)*(l-z)) if i==1 else (l*l-z,l*l-z)
   assert n(F-F0)==n(G-G0)==0
  R.append(dict(eps=[i,j],X=str(F),Y=str(G),resultant=str(s.factor(rx))))
for i,k in enumerate((2,1)):
 d=[w**j*z for j in range(3)];S=n(sum(x**k*(1-x)**3 for x in d));assert n(S-((-1 if i==0 else 1)*9*z**3))==0
Path('C-FMM-579-Diagonal-cycle-spectral-audit.json').write_text(json.dumps(R,indent=2));print(R)
