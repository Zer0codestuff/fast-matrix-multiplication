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
print('piv',pi,flush=True)
# Preserve both kernel chart pivot numerators explicitly for the excluded specializations.
for cols in [(0,1,2,3),(0,1,2,4)]:
 W=DomainMatrix([[Mdata[r][j] for j in cols] for r in (0,1,3,4)],(4,4),d).det()
 print('pivot',cols,out(W),flush=True)
assert len(rest)==2
R,s,t=ring('s,t',d)
V=[R(n[0])*s+R(n[1])*t for n in N]
print('V built',flush=True)
FF=[[f(z) for z in k] for k in FF.tolist()];GG=[[f(z) for z in k] for k in GG.tolist()]
print('F,G built',flush=True)
J=[sum(V[(i+1)%3]*V[(i+2)%3]*R(FF[i][k])-V[3+(i+1)%3]*V[3+(i+2)%3]*R(GG[i][k]) for i in range(3)) for k in range(3)]
print('mean equations built',flush=True)
W=[Poly.from_dict({(k[1],):v for k,v in w.items()},Symbol('t'),domain=d) for w in J];
D0=d.domain;R0=[]
for i,j in [(0,1),(0,2),(1,2)]:
 r=W[i].rep.resultant(W[j].rep);rr=Poly.from_dict(r.numer.to_dict(),q,domain=D0)
 R0.append(rr);print('resultant',i,j,'degree',rr.degree(),flush=True)
print('mean resultant gcd',factor(gcd_list(R0).as_expr(),extension=ext),flush=True)
V0=[Poly.from_dict(w.get((0,2),d.zero).numer.to_dict(),q,domain=D0) for w in J];print('chart s=0 gcd',factor(gcd_list(V0).as_expr(),extension=ext),flush=True)
