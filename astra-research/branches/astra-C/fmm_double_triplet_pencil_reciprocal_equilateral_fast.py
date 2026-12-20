from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
from fmm_double_triplet_pencil_algebraic_util import *
from sympy.polys.rings import ring
from itertools import combinations
w=omega;d=algebraic_domain(q);ext=sqrt(-3)
def f(z):return expr_to_frac(z,d,q)
def out(z):return factor(d.to_sympy(z),extension=ext)
p0=1+w-w*q;FF=F.subs(p,p0);GG=G.subs(p,p0);A=A.subs(p,p0);M=matrix_to_dm(A,d,q);Mdata=M.to_list()
R0,pi=M.rref(method='GJ');R0=R0.to_list();rest=[j for j in range(6) if j not in pi];
N=[[d.zero for j in rest] for k in range(6)]
for j,k in enumerate(rest):
 N[k][j]=d.one
 for t,h in enumerate(pi):N[h][j]=-R0[t][k]
print('piv',pi,'kernel',[[out(x) for x in z] for z in N],flush=True)
# Gcd of all maximal minors: actual exceptional points after excluding p q (p-1)(p-q)(q-1)=0.
D0=d.domain;witness=[];g=None
for i in combinations(range(5),len(pi)):
 for j in combinations(range(6),len(pi)):
  W=DomainMatrix([[Mdata[r][s] for s in j] for r in i],(len(pi),len(pi)),d).det()
  if not W:continue
  pp0=Poly.from_dict(W.numer.to_dict(),q,domain=D0)
  if g is None or g.gcd(pp0).degree()<g.degree():witness.append((i,j,out(W)))
  g=pp0 if g is None else g.gcd(pp0)
print('minor gcd',factor(g.as_expr(),extension=ext),'witness',witness,flush=True)
assert len(rest)==2
R,s,t=ring('s,t',d)
V=[n[0]*s+n[1]*t for n in N]
FF=[[f(z) for z in k] for k in FF.tolist()];GG=[[f(z) for z in k] for k in GG.tolist()]
J=[sum(V[(i+1)%3]*V[(i+2)%3]*FF[i][k]-V[3+(i+1)%3]*V[3+(i+2)%3]*GG[i][k] for i in range(3)) for k in range(3)]
D0=sum(f(diff(Dsk,vi).subs(p,p0))*Vi for vi,Vi in zip(v,V));HZ=sum(f(diff(z0,vi).subs(p,p0))*Vi for vi,Vi in zip(v,V));KK=f(K.subs(p,p0))
G0=3*KK**2*(V[0]*V[1]*V[2]-V[3]*V[4]*V[5])-D0**2*HZ
for i,W in enumerate([*J,G0,D0,HZ]):print('eq',i,{k:out(v) for k,v in W.items()},flush=True)
W=[Poly.from_dict({(k[1],):v for k,v in w.items()},Symbol('t'),domain=d) for w in [*J,G0]];G0=gcd_list(W);print('projective gcd chart s=1',[(k,out(v)) for k,v in G0.rep.to_dict().items()],flush=True)
print('mean resultants',[out(W[i].resultant(W[j])) for i,j in [(0,1),(0,2),(1,2)]],flush=True)
