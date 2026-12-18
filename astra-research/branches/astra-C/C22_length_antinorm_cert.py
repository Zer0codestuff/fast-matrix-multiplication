"""Symbolic certificate for the exact lower spectral radius of C10 half turns."""
from pathlib import Path
import json
from sympy import symbols, Rational, factor, expand, cancel
w,z=symbols('w z');s=symbols('s');r=(2*w-1)/(2-w);x=r-w;t=w*r
assert cancel(t-(1+2*x))==0
th=Rational(1,2)+(1/w-Rational(1,2))*z
a=(1+x*th)/r;b=w*th
eta=(w*w*a-1)/(w-1)
gap=factor(b-a/2-(th-Rational(1,2))*(r*r+eta*(r-r*r)))
assert cancel(gap-3*(w-1)*(w+1)*(z-1)*((2*w-1)*z-1)/(4*(2*w-1)))==0
lb=factor(w*w*(1+x/2)-r)
assert cancel(lb-(w-1)**2*(w*w+2)/(2*(2-w)))==0
assert cancel(w*(1+x/w)-r)==0
z1=factor((w*w*a).subs(z,1/t));z2=factor((w*w*b).subs(z,1/t));g1=factor(z1-1);g2=factor(w-z1);g3=factor(z1+z2-1-w);
pol=w**4-w**3+w**2-3*w+3
assert expand(pol.subs(w,1+s))==1+4*s*s+3*s**3+s**4
assert cancel(g1-(w-1)*pol/(2*w-1)**2)==0
assert cancel(g2-(2-w)*(w-1)**2*(w+1)**2/(2*w-1)**2)==0
assert cancel(g3-3*(w-1)**3*(w+1)**2/(2*w-1)**2)==0
# k≥2: z=t^(-k) ≤t^(-2), and t^2>2w−1 on 1<w<2.
assert cancel((t*t-(2*w-1))*(2-w)**2-2*(w-1)*(2*w-1)*(w*w+2))==0
# k=0 is the equality L B/r = R.
assert cancel((w*a).subs(z,1)-1)==0 and cancel((w*b).subs(z,1)-w)==0
q=dict(w='1<w<2',r=str(r),x=str(factor(x)),same_direction='L_k A/r = L_{k+1}',cross_chord_gap=str(gap),k1=['1<=z1<=w','z1+z2>=1+w',str(g3)],lower_spectral_radius=r'(x+sqrt(x^2+8x+4))/2',scope='all unit-weight A/B half-turn schedules using C10 guards, not an obstruction to new packing')
(Path(__file__).resolve().parent/'C-FMM-29-asymptotic-length-antinorm-cert.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
