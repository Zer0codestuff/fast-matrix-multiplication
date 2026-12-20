"""Exact cyclotomic checks for C580 final support/product obstructions."""
from pathlib import Path
import sympy as s,json
w,R,S,T,U=s.symbols('w R S T U');Q=s.QQ.frac_field(R,S,T,U);g=s.Poly(w*w+w+1,w,domain=Q)
def n(x):
 a,b=s.fraction(s.cancel(x));return (s.Poly(a,w,domain=Q)*s.Poly(b,w,domain=Q).invert(g)).rem(g).as_expr().expand()
d=[-1,w+1,-w];a=[n((1+v)/(1-v)) for v in d];f=[n(v+1) for v in a];ff=[n(v-1) for v in a];fu=f[1:]+f[:1];fuf=ff[1:]+ff[:1];
V=s.Matrix([[n(v**j) for v in d] for j in range(3)]);m=s.Matrix([1,w+1,w]);assert (V.inv()*m).applyfunc(n)==s.Matrix([0,1,0]);
P=[]
for j,(r,q) in enumerate([(s.Matrix([R,1,0]),s.Matrix([0,1,U])),(s.Matrix([0,1,S]),s.Matrix([T,1,0]))]):
 rp=r.multiply_elementwise(s.Matrix([n(f[i]/fu[i]) for i in range(3)]));qp=q.multiply_elementwise(s.Matrix([n(fu[i]/f[i]) for i in range(3)]));
 def B(D,r,s0):
  M=s.diag(*D);t=n((r.T*M*s0)[0]);H=M*s0*r.T*M/t;return (M-H).applyfunc(n)
 X0=B(f,r,qp);X1=B(ff,r,qp);Y0=B(fu,q,rp);Y1=B(fuf,q,rp);
 Xs=(X1+w*X0).applyfunc(n);Ys=(Y1+w*w*Y0).applyfunc(n);
 # The shared degree has coefficient at x0 or y2 where the derivative supported on the missing coord must vanish.
 if j==0:
  assert Xs[0,0]!=0 and Ys[2,2]!=0
  assert all(Xs[u,v]==0 for u,v in __import__('itertools').product(range(3),range(3)) if v!=0)
  assert all(Ys[u,v]==0 for u,v in __import__('itertools').product(range(3),range(3)) if v!=2)
  p,q0,expect=2,0,R*U/4;required=R*U
 else:
  assert Ys[2,2]!=0 and Xs[0,0]!=0
  assert all(Ys[u,v]==0 for u,v in __import__('itertools').product(range(3),range(3)) if u!=2)
  assert all(Xs[u,v]==0 for u,v in __import__('itertools').product(range(3),range(3)) if u!=0)
  p,q0,expect=0,2,S*T;required=n(rp[1]*rp[2]*qp[0]*qp[1]);assert required==4*S*T
 Xratio=n(f[p]*qp[p]/(f[1]*qp[1])-ff[p]*qp[p]/(ff[1]*qp[1]));Yratio=n(f[q0]*r[q0]/(f[1]*r[1])-ff[q0]*r[q0]/(ff[1]*r[1]));
 Hrs=n((r.T*s.diag(*f)*q)[0]/2);Hrpsp=n((rp.T*s.diag(*f)*qp)[0]/2);assert Hrs==Hrpsp
 prod=n(Hrs**3/(-3)*Xratio*Yratio);assert prod==expect and n(required-prod)!=0
 P.append({'case':j,'shared_X':[[str(s) for s in r] for r in Xs.tolist()],'shared_Y':[[str(s) for s in r] for r in Ys.tolist()],'center_product':str(prod),'required_product':str(required)})
Path('C-FMM-580-Diagonal-cycle-final-audit.json').write_text(json.dumps(P,indent=2));print(P)
