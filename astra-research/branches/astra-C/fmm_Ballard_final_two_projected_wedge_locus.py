"""Classify the remaining low-rank projected wedge spaces after exact linear constraints."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from math import lcm
from sympy import symbols,Poly,QQ,Matrix,groebner,factor_list
from itertools import product,combinations,permutations,combinations_with_replacement
from types import SimpleNamespace
a=SimpleNamespace(cap=150)
helper=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text()
exec('p=65521\ndef piv('+helper.split('def piv(')[1].split('def candidates')[0])
exec('def determinant_coeffs('+helper.split('def determinant_coeffs(')[1].split('O=[];tries=0')[0])
helper=Path('fmm_Ballard_nine_lowrank_locus.py').read_text().split('def classify(')[1].split('\nO={}')[0]
exec('def classify('+helper)
W0=wedge_template(6)
H=Matrix.zeros(24)
for i in range(4):
 r=list(combinations(range(4),3)).index(tuple(x for x in range(4) if x!=i))
 H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
O=[]
for ix,mode,cover in [('352',0,'C-FMM-393-Ballard-352-wedge-quotient-rankone.json'),('273',2,'C-FMM-394-Ballard-273-wedge-quotient-rankone.json')]:
 ids=S[ix];A,B,C=make_terms(ids,mode,None)
 P=load(cover)
 for q in P:
    v=q['anchor'];k=next(i for i,x in enumerate(v) if x)
    J=[Matrix([v])]+[Matrix.eye(5)[i,:] for i in range(5) if i!=k]
    F=native(6,(A,B,C))
    X=F if q['side']=='left' else H*F.T
    Q=Matrix.hstack(*X.T.nullspace()).T
    E=Matrix.vstack(*(Q*D for D in W0))
    ip=q['complement'];D=E[:,ip]
    G0=[r['linear'] for r in q['constraints']]
    U=Matrix.hstack(*Matrix(G0).nullspace())
    N=D*U;n=N.cols;b=Q.rows;c=len(W0)
    scale=lcm(*(g.q for g in N))
    M=np.array([[[int(N[j*b+i,t]*scale) for t in range(n)] for j in range(c)] for i in range(b)],dtype=np.int64)
    G,mons,locs=determinant_coeffs(M,2);_,pr=piv(G);inds=[j for _,j in pr]
    xs=symbols('a:'+str(n));mmm=[xs[i]*xs[j] for i,j in mons]
    GI=[sum(int(q)*m for q,m in zip(g,mmm) if q) for g in G[inds]]
    strata=[]
    for j in range(n):
       su={xs[i]:int(i==j) for i in range(j+1)}
       eq=[q.xreplace(su).expand() if hasattr(q,'xreplace') else q for q in GI]
       eq=[Poly(w,*xs,domain='QQ').as_expr() for w in eq]
       ans,cc=classify(eq,xs[j+1:])
       strata.append(dict(first_nonzero=j,components=ans))
       print(ix,q['side'],'dim',n,'chart',j,'components',len(ans),'residual',sum(z['tags']!='linear' for z in ans),'calls',cc,flush=True)
    O.append(dict(case=int(ix),side=q['side'],mode=mode,anchor=v,dim=n,minor_indices=inds,strata=strata))
    Path('C-FMM-397-Ballard-final-two-wedge-locus.json').write_text(json.dumps(O,indent=2))
