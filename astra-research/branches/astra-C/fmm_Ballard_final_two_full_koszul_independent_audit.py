"""Audit rank≤8 exclusions using exact complete Koszul image-extension covers."""
from pathlib import Path
src=Path('fmm_Ballard_nine_lowrank_independent_audit.py').read_text()
a=src.index('def expand_span');b=src.index('def audit_locus')
from itertools import product,combinations,permutations
from sympy import Matrix,Poly,Rational,symbols,groebner,factor_list
from math import lcm
import json,argparse
p=argparse.ArgumentParser();p.add_argument('--case',choices=('273','352'),required=True);p.add_argument('--out',required=True);a0=p.parse_args()
from fmm_ballard_standard_cyclic_two_fixed import seed
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for s in range(3):
  for v in uu:terms.append([v[(j-s)%3].tolist() for j in range(3)])
exec(src[a:b])
S=json.loads(Path('C-FMM-392-Ballard-nine-verified-coverage.json').read_text())
r=json.loads(Path('C-FMM-404-Ballard-352-full-koszul-extension.json' if a0.case=='352' else 'C-FMM-405-Ballard-273-full-koszul-extension.json').read_text())
assert r['ids']==S['case_ids'][a0.case]
[A,B,C],_=get_A_bases(r['ids'],r['mode'])
assert (A.rows,B.rows,C.rows)==(5,6,6)
Z=[B*Matrix.diag(*list(A[k,:]))*C.T for k in range(5)]
two=list(combinations(range(5),2));three=list(combinations(range(5),3))
G=Matrix.zeros(60);W0=[]
for i,(a,b,c) in enumerate(three):
 for k,l,j,s in [(a,b,c,1),(a,c,b,-1),(b,c,a,1)]:
    z=two.index((k,l))
    G[i*6:(i+1)*6,z*6:(z+1)*6]=s*Z[j]
for k,l in two:
 W=Matrix.zeros(60,30)
 for j in range(5):
    if j in (k,l):continue
    i=three.index(tuple(sorted((k,l,j))))
    W[i*6:(i+1)*6,j*6:(j+1)*6]=(-1)**(int(k<j)+int(l<j))*Matrix.eye(6)
 W0.append(W)
assert G.rank()==r['koszul_rank']
def rank1_span(U):
 if not U.cols:return U
 n=U.cols;x=symbols('a:'+str(n));G0=Matrix(5,6,list(U*Matrix(x)))
 eq=[minordet(G0,I,J) for I,J in product(combinations(range(5),2),combinations(range(6),2))]
 L=Matrix.zeros(0,n)
 for k in range(n):
    su={x[i]:int(i==k) for i in range(k+1)}
    for W in decompose([e.xreplace(su) for e in eq],Matrix([su.get(u,u) for u in x]),list(x[k+1:])):
        L=join(L,W)
 return U*L.T
def coeff_system(D,U,b,c):
 n=U.cols;x=Matrix(symbols('a:'+str(n)))
 e=D*x*lcm(*(v.q for v in D));M=Matrix(c,b,list(e)).T
 h=U*x*lcm(*(v.q for v in U));Z=Matrix(5,6,list(h))
 coeff=[(M,I,J) for I,J in product(combinations(range(b),2),combinations(range(c),2))]
 coeff.extend((Z,I,J) for I,J in product(combinations(range(5),2),combinations(range(6),2)))
 return list(x),coeff
def only(coeff,L):
 cache={}
 for j in L:
    i=int(j);A,I,J=coeff[i];cache[i]=minordet(A,I,J)
 return cache
out=[]
Dlist=r['sides'] if a0.case=='273' else [d for d in r['sides'] if d['side']=='left']+[dict(side='right',rank_zero_only=True)]
for d in Dlist:
 side=d['side'];X0=G
 if side=='right':
    R=[]
    for J in three:
      I=tuple(i for i in range(5) if i not in J);z=two.index(I)
      R.append((-1)**sum(i>j for i in I for j in J)*G.T[z*6:(z+1)*6,:])
    X0=Matrix.vstack(*R)
 Q=perp(X0.T)
 D=Matrix.vstack(*(Q*W for W in W0));b=Q.rows;c=10
 T=Matrix.vstack(*Z) if side=='left' else Matrix.vstack(*(Z0.T for Z0 in Z))
 K=rank1_span(perp(D).T)
 if d.get('rank_zero_only'):
    assert K.rank()<K.row_join(T).rank()
    out.append(dict(side=side,rank_zero_span=K.rank(),rank_zero_augmented=K.row_join(T).rank(),rank_zero_only=True,proved=True))
    print(a0.case,side,'independent audit verified rank-zero obstruction',flush=True)
    continue
 assert K.rank()==d['rank0'] and K.row_join(T).rank()==d['rank0_aug'] and K.rank()<K.row_join(T).rank()
 xx,coeff=coeff_system(D,Matrix.eye(30),b,c)
 C0=only(coeff,set().union(*(s['cert'].keys() for s in d['linear'])))
 H=[]
 for s in d['linear']:
    q=sum(Rational(v)*C0[int(i)] for i,v in s['cert'].items())
    l=sum(u*v for u,v in zip(s['l'],xx));assert l!=0
    assert Poly(l*l-q,*xx,domain='QQ').is_zero
    H.append(s['l'])
 U=perp(Matrix(H) if H else Matrix.zeros(0,30)).T
 V=D*U;n=V.cols;assert n==d['remaining']
 x,coeff=coeff_system(V,U,b,c)
 P0=only(coeff,d['minor_indices']);opts=[]
 for s in d['strata']:
    j=s['j'];su={x[t]:int(t==j) for t in range(j+1)}
    goals=[]
    for u in s['branches']:
       v=su|{symbols(k):Poly(q,*x).as_expr() for k,q in u['subs'].items()}
       z=Matrix([v.get(x0,x0) for x0 in x]);y=[symbols(c0) for c0 in u['vars']]
       W=canon(Matrix([list(z.subs({v:0 for v in y}))]+[list(z.diff(v)) for v in y]))
       goals.append(W)
       P1=V*W.T;E=Matrix.hstack(*(P1[i*b:(i+1)*b,:] for i in range(c)))
       if E.rank()==0:continue
       T0=perp(E.T)*Q
       S0=perp(Matrix.vstack(*(T0*W for W in W0))).T
       R0=rank1_span(S0)
       rs,rt=R0.rank(),R0.row_join(T).rank()
       assert rt>rs,(side,j,rs,rt)
       opts.append(dict(chart=j,envelope=E.rank(),allowed=S0.cols,rank_one_span=rs,augmented=rt))
    decompose([q.xreplace(su) for q in P0.values()],Matrix([su.get(z,z) for z in x]),list(x[j+1:]),goals)
 out.append(dict(side=side,rank_zero_span=K.rank(),rank_zero_augmented=K.row_join(T).rank(),options=opts,proved=True))
 print(a0.case,side,'independent audit verified',len(opts),'envelopes',flush=True)
Path(a0.out).write_text(json.dumps(dict(case=r['case'],mode=r['mode'],ids=r['ids'],koszul_rank=G.rank(),audit=out),indent=2))
