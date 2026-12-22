"""Look for lower-body rank by a genuine vanishing slot on the three-diagonal chart."""
from pathlib import Path
from itertools import product
from functools import reduce
from flint import fmpq_mpoly_ctx
import sympy as sp
import json
p=Path(__file__).parent
D=json.loads((p/'verify_F440_independent_diagonal_symbolic.json').read_text())
q=fmpq_mpoly_ctx.get(('u0','u1','u2'),'lex');o=q.constant(1)
X=q.gens();t=tuple(sp.symbols('u0 u1 u2'));z=sp.Symbol('z')
def parse(z):return q.from_dict({tuple(k):v for k,v in z})
def lcm(a,b):
 v=a*b//a.gcd(b)
 return v/v.leading_coefficient()
def toS(v):
 return sum(sp.Rational(str(c))*sp.prod(u**int(h)for u,h in zip(t,k))for k,c in v.to_dict().items())
P=[];globalD=o
for j,s in enumerate(D['s']):
 Ns=[];content=[]
 for a in range(3):
  M=[[parse(z)for z in v]for v in s[a]]
  d=reduce(lcm,[r for x,r in M],o);globalD=lcm(globalD,d)
  N=[x*(d//r)for x,r in M]
  g=reduce(lambda x,y:x.gcd(y),N,q.constant(0))
  assert g
  Ns.append([v//g for v in N if v])
  content.append((g,d))
 n=content[0][0]*content[1][0]*content[2][0]
 d=content[0][1]*content[1][1]*content[2][1]
 t0=n.gcd(d);n//=t0;d//=t0
 assert n.is_constant()
 P.append((Ns,d))
x=reduce(lambda a,b:a*b,[1+2*u for u in X],o)
H=[];bad=[]
for j,(N,d) in enumerate(P):
 for a,U in enumerate(N):
  if any(v.is_constant() for v in U):
   continue
  Ik=[toS(g)for g in U]
  G=sp.groebner(Ik,*t,order='grevlex',domain=sp.QQ)
  if G.contains(sp.Integer(1)):
   H.append([j,a,'no zeros']);continue
  # The target can become singular only if an exterior coordinate x_a vanishes.
  D0=toS(x*d)
  B=sp.groebner(G.exprs+[z*D0-1],z,*t,order='grevlex',domain=sp.QQ)
  if B.contains(sp.Integer(1)):
   H.append([j,a,'no zero on finite target-unit / slot-pole-free locus']);continue
  E=sp.groebner(G.exprs+[z*toS(globalD*x)-1],z,*t,order='lex',domain=sp.QQ)
  print('possible endpoint',j,a,'core regular too',not E.contains(sp.Integer(1)),'eq',G,flush=True)
  bad.append([j,a,not E.contains(sp.Integer(1)),[str(v)for v in E.exprs],[str(v)for v in G.exprs]])
print('nonconstant factor inventories',len(H)+len(bad),'possible endpoint count',len(bad),flush=True)
(p/'scout_F440_rank16_endpoints.json').write_text(json.dumps(dict(bad=bad,closed=H),indent=2)+'\n')
