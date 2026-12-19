"""Exploit the exact 3D allowable wedge-image space on Ballard case 449."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from sympy import symbols,groebner,linsolve,factor
rec=load('C-FMM-386-Ballard-final-three-Koszul-image.json')[0]
A,B,C=make_terms(rec['ids'],rec['mode'],None)
J=[Matrix([v]) for v in rec['first']]
M0=[B*Matrix.diag(*list(v*A))*C.T for v in J]
M=[q*M0[0].inv() for q in M0[1:]]
F=native(6,(A,B,C));W=spaces(F,6);assert len(W)==3
As=[[w[6*i:6*(i+1),:] for i in range(4)] for w in W]
I=list(combinations(range(4),2))
P=Matrix([[sum((As[s][i][u] if t==j else -As[s][j][u] if t==i else 0) for _ in range(1))
          for s,t in product(range(3),range(4))] for (i,j),u in product(I,range(6))])
T=Matrix.vstack(*[M[j]*M[i]-M[i]*M[j] for i,j in I]) # sign for UL commuting completion
K=P.nullspace()
print('wedge system rank',P.rank(),'null',len(K),flush=True)
try:
 Z,par=P.gauss_jordan_solve(T)
except ValueError:
 print('NO WEDGE FACTORIZATION even via 3 basis',flush=True)
 Path('C-FMM-387-Ballard-case449-completion.json').write_text(json.dumps(dict(proved=True,step='linear outside image',case=449,first=rec['first'])))
 raise SystemExit(0)
Z=Z.subs({v:0 for v in par})
ZZ=[Matrix([[Z[s*4+t,j] for t in range(4)] for s in range(3)]) for j in range(6)]
KK=[Matrix([[v[s*4+t] for t in range(4)] for s in range(3)]) for v in K]
l=symbols('a:3');q=Matrix([l])
pl=[]
for k in range(3):
  b={l[i]:int(i==k) for i in range(k+1)}
  a=q.subs(b);vars=l[k+1:]
  Q=Matrix.hstack(*[(a*v).T for v in KK]) if KK else Matrix.zeros(4,0)
  V=Matrix.hstack(*[(a*v).T for v in ZZ])
  if Q.cols==0:
     E=list(V)
     G=groebner(E,*vars,domain='QQ') if vars else None
     pl.append(dict(first_nonzero=k,equations=list(map(str,E)),groebner=list(map(str,G)) if G else []))
     continue
  H=Q.row_join(V)
  print('lambda chart',k,'K0 reduced',Q,flush=True)
  solutions=[]
  for r in range(min(Q.rows,Q.cols)+1):
     qr=[Q.extract(I0,J0).det().expand() for I0,J0 in product(combinations(range(Q.rows),r),combinations(range(Q.cols),r))]
     if not any(qr):continue
     eq=[H.extract(I0,J0).det().expand() for I0,J0 in product(combinations(range(4),r+1),combinations(range(H.cols),r+1))]
     for a0 in qr:
        if not a0:continue
        ee=symbols('ee')
        G=groebner([*(x for x in eq if x),a0*ee-1],*vars,ee,domain='QQ',order='grevlex')
        solutions.append(dict(r=r,pivot=str(a0),groebner=list(map(str,G))))
  pl.append(dict(first_nonzero=k,solutions=solutions))
  print(pl[-1],flush=True)
Path('C-FMM-387-Ballard-case449-completion.json').write_text(json.dumps(dict(case=449,first=rec['first'],kernel=len(K),charts=pl),indent=2))
