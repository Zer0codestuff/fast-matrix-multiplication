"""Independent exact replay for the Ballard rank-ten projected anchor witnesses."""
from pathlib import Path
from itertools import combinations, product
from math import comb
from sympy import Matrix, Poly, QQ, factor, groebner, symbols, expand
from sympy.polys.matrices import DomainMatrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import json
F,U=seed(); terms=[[list(t)]*3 for t in F]
for block in (U[:3],U[3:]):
 for off in range(3):
  for v in block:terms.append([list(v[(j-off)%3]) for j in range(3)])
D=json.loads(Path('C-FMM-534-Ballard-ten-anchor-chart-witness.json').read_text());out={}

def det(X):
 d=DomainMatrix.from_Matrix(X);return d.domain.to_sympy(d.det())

def reconstruction(z):
 d,b,c=z['dims'];J=z['coords'];m=z['mode'];rows=[[ [int(terms[s][(m+j)%3][i]) for s in z['ids']] for i in J[(m+j)%3]] for j in range(3)]
 assert list(map(len,rows))==[d,b,c] and len(z['ids'])==10
 M=[Matrix(b,c,lambda i,j:sum(a*v*w for a,v,w in zip(x,rows[1][i],rows[2][j]))) for x in rows[0]]
 assert Matrix([list(s) for s in M]).rank()==d
 return M

def quad(B):
 pairs=list(combinations(range(len(B)),2));mon=[(i,i) for i in range(len(B))]+pairs
 d,c=B[0].shape
 return Matrix([[expand(B[s][i,u]*B[t][j,v]-B[s][i,v]*B[t][j,u]+(B[t][i,u]*B[s][j,v]-B[t][i,v]*B[s][j,u] if s!=t else 0)) for s,t in mon] for (i,j),(u,v) in product(combinations(range(d),2),combinations(range(c),2))])
for ix in ('206','254'):
 z=D[ix][0];M=reconstruction(z);d,b,c=z['dims'];k=10-d;assert k==z['k'];x=symbols('a:'+str(d));
 piv=z['eliminated'];ell=z['hyperplane'];y=[i for i in range(d) if i!=piv];u=[x[i] for i in y];H=[(Matrix.eye(d)[:,i]-(ell[i]/QQ(ell[piv]))*Matrix.eye(d)[:,piv]) for i in y];H=[Matrix(q) for q in H]
 assert all((Matrix([ell])*h)[0]==0 for h in H)
 LS=Matrix([ell]).nullspace();assert H==LS
 x0=(1-sum(ell[i]*x[i] for i in y))/ell[piv];Z=sum(((x0 if i==piv else x[i])*m for i,m in enumerate(M)),Matrix.zeros(b,c))
 minors=[det(Z[list(I),list(J)]) for I,J in product(combinations(range(b),k+1),combinations(range(c),k+1))];
 G=groebner([a for a in minors if a],*u,domain='QQ');
 target=[x[0],x[2]*(x[2]-1),x[3],x[4],x[5],x[6]] if ix=='206' else [x[1],x[2],x[3]+x[6]-1,x[4]+x[6]-1,x[5]+x[6]-1,x[7]]
 assert list(G)==list(groebner(target,*u,domain='QQ'))
 cases=[({x[0]:0,x[2]:t,x[3]:0,x[4]:0,x[5]:0,x[6]:0},None) for t in (1,0)] if ix=='206' else [({x[1]:0,x[2]:0,x[3]:1-x[6],x[4]:1-x[6],x[5]:1-x[6],x[7]:0},x[6])]
 L=[]
 for (fix,u0),res in zip(cases,z['witnesses']):
  A=Z.subs(fix,simultaneous=True);C=[]
  for w in res['witnesses']:
   typ,I,J,i0,j0,ii,jj=w['witness'];assert typ=='quadrics' and len(I)==len(J)==k
   I0=[i for i in range(b) if i not in I];J0=[j for j in range(c) if j not in J];D0=A[I,J];del0=det(D0);D1=D0.inv();P=Matrix.eye(b)[:,I0].T-A[I0,J]*D1*Matrix.eye(b)[:,I].T;R=Matrix.eye(c)[:,J0]-Matrix.eye(c)[:,J]*D1*A[I,J0];
   # Use the inverse over Q(a) and re-clear the common pivot, independent of the adjugate replay.
   P=(del0*P).applyfunc(lambda q:q.cancel());R=(del0*R).applyfunc(lambda q:q.cancel());assert (P*A).applyfunc(expand)==Matrix.zeros(b-k,c) and (A*R).applyfunc(expand)==Matrix.zeros(b,c-k)
   S=[sum((h[i]*s for i,s in enumerate(M)),Matrix.zeros(b,c)) for h in H];Q0=[s*R for s in S];Q1=[P*s for s in S];W=Matrix([[*list(a),*list(b)] for a,b in zip(Q0,Q1)]);Q=quad(Q0).col_join(quad(Q1));
   assert len(i0)==len(j0)==d-1 and len(ii)==len(jj)==comb(d,2)-(d-1)+1
   g=expand(del0*det(W[i0,j0])*det(Q[ii,jj]));assert g==expand(Poly(w['polynomial'],u0).as_expr()) if u0 is not None else g==int(w['polynomial']);assert g!=0;C.append(g)
  if u0 is not None:
   gd=Poly(C[0],u0,domain='QQ');
   for e in C[1:]:gd=gd.gcd(Poly(e,u0,domain='QQ'))
   assert gd.degree()==0
  L.append(list(map(lambda g:str(factor(g)),C)))
 out[ix]={'ids':z['ids'],'mode':z['mode'],'dims':z['dims'],'hyperplane':ell,'groebner':[str(q) for q in G],'anchor_exclusion_polynomials':L,'exact_rank':10};print(ix,out[ix],flush=True)
Path('C-FMM-536-Ballard-ten-anchor-exact-audit.json').write_text(json.dumps(out,indent=2))
