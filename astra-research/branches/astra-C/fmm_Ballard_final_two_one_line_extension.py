"""Finite cover of all one-line extensions of the compound commutator images."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from sympy import symbols,Poly,Matrix
from itertools import product,combinations
W0=wedge_template(6);H=Matrix.zeros(24)
for i in range(4):
 r=list(combinations(range(4),3)).index(tuple(x for x in range(4) if x!=i))
 H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
K=load('C-FMM-397-Ballard-final-two-wedge-locus.json')
L={352:load('C-FMM-393-Ballard-352-wedge-quotient-rankone.json'),273:load('C-FMM-394-Ballard-273-wedge-quotient-rankone.json')}
def rankbasis(M):
 R,j=M.T.rref();return M[:,list(M.rref()[1])]
def value_basis(d,allow_residual=True):
 n=d['dim'];x=symbols('a:'+str(n));O=[]
 for s in d['strata']:
    j=s['first_nonzero'];su={x[t]:int(j==t) for t in range(j+1)}
    for t in s['components']:
       assert allow_residual or t['tags']=='linear'
       v=su|{symbols(k):Poly(w,*x).as_expr() for k,w in t['subs'].items()}
       o=Matrix([v.get(x0,x0) for x0 in x])
       var=[symbols(u) for u in t['vars']]
       m=Matrix.hstack(o.subs({w:0 for w in var}),*(o.diff(w) for w in var))
       O.append(m)
 return O
def left_whole(M):
 return sp(M) if False else spaces(M,6)
O=[]
for rr in K:
 ix=rr['case'];mode=rr['mode'];ids=S[str(ix)];A,B,C=make_terms(ids,mode,None);v=rr['anchor'];k=next(i for i,x in enumerate(v) if x)
 J=[Matrix([v])]+[Matrix.eye(5)[i,:] for i in range(5) if i!=k]
 M0=[B*Matrix.diag(*list(v*A))*C.T for v in J]
 MM=[q*M0[0].inv() for q in M0[1:]]
 F=native(6,(A,B,C));d=P0=next(q for q in L[ix] if q['side']==rr['side'])
 X=F if rr['side']=='left' else H*F.T
 Q=Matrix.hstack(*X.T.nullspace()).T
 D=Matrix.vstack(*(Q*T for T in W0));ip=d['complement'];G0=[x['linear'] for x in d['constraints']]
 U=Matrix.hstack(*Matrix(G0).nullspace());NN=D[:,ip]*U
 Qt=Q.rows;Y=[]
 for Z in value_basis(rr):
    G=NN*Z
    E=Matrix.hstack(*(G[i*Qt:(i+1)*Qt,:] for i in range(6)))
    Y.append(rankbasis(E))
 T=Matrix.vstack(*[(MM[i]*MM[j]-MM[j]*MM[i]) if rr['side']=='left' else (MM[i]*MM[j]-MM[j]*MM[i]).T for i,j in combinations(range(4),2)])
 res=[]
 clean=True
 for E in Y:
    Qt0=Matrix.hstack(*E.T.nullspace()).T
    P=Matrix.vstack(*(Qt0*Q*T0 for T0 in W0))
    V=P.nullspace()
    ans=dict(envelope=E.cols,allowed=len(V))
    if len(V)>1:
       Z=[[v[6*i:6*(i+1),:] for i in range(4)] for v in V]
       N=Matrix([[(Z[s][i][u] if v==j else -Z[s][j][u] if v==i else 0)
          for s,v in product(range(len(Z)),range(4))] for (i,j),u in product(combinations(range(4),2),range(6))])
       a,b=N.rank(),N.row_join(T).rank()
       ans.update(wedge_rank=a,augmented_rank=b)
       if a==b:clean=False
    res.append(ans)
 ret=dict(case=ix,mode=mode,side=rr['side'],base_allow=D.cols-D.rank(),envelopes=res,excluded_at_anchor=clean)
 O.append(ret);print(ret,flush=True)
 Path('C-FMM-399-Ballard-final-two-line-extension-results.json').write_text(json.dumps(O,indent=2))
