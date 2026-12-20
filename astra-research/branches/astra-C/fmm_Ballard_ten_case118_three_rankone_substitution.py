"""Simultaneous rank-one-slice basis exchange followed by saturated quotient tests."""
from pathlib import Path
from itertools import product,combinations
import json
from sympy import Matrix,expand,groebner,symbols,sympify
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
src=Path('fmm_Ballard_ten_degree45_slice_locus.py').read_text()
class A:cap=300
a=A()
exec(src[src.index('def classify('):src.index('O={}\nfor ix')])
D=json.loads(Path('C-FMM-650-Ballard-case118-rank1-locus.json').read_text())['118'][0]
Ds=[len(D['coordinates'][j]) for j in range(3)];T=reconstruction({'dims':Ds,'coords':D['coordinates'],'mode':0,'ids':D['ids']})
rr=[2,4,6];assert all(T[i].rank()==1 for i in rr)
def f(x):
 i,j=next((i,j) for i,j in product(range(x.rows),range(x.cols)) if x[i,j]);return x[:,j],x[i,:].T/x[i,j]
A0,B0=zip(*(f(T[i]) for i in rr));O={}
def test(L1,k,cap=300):
 L=Matrix([list(q) for q in L1]);d=len(L1);assert L.rank()==d
 if d>k:return {'proved':'flattening'}
 if d<k:return {'rank':d}
 x=symbols('q:'+str(d));M=sum((z*q for z,q in zip(x,L1)),Matrix.zeros(*L1[0].shape));es=[]
 for i,j in combinations(range(M.rows),2):
  for k0,l0 in combinations(range(M.cols),2):
   z=expand(M[i,k0]*M[j,l0]-M[i,l0]*M[j,k0]);z and es.append(z)
 exact=True;spans=[];outs=[]
 for j in range(d):
  S={t:int(i==j) for i,t in enumerate(x[:j+1])};R,calls=classify([z.xreplace(S).expand() for z in es],x[j+1:]);exact &= all(z['tags']=='linear' for z in R);outs.append({'chart':j,'strata':R,'calls':calls})
  for z in R:
   if z['tags']!='linear':continue
   w=Matrix([sympify(z['subs'].get(str(t),S.get(t,t))) for t in x]);u=[symbols(k) for k in z['vars']];spans.append(w.subs({t:0 for t in u}));spans.extend(w.diff(t) for t in u)
 rank=Matrix.hstack(*spans).rank() if spans else 0
 return {'rank':d,'span':rank,'atlas_complete':exact,'charts':outs,'proved':'saturated rank-one span' if exact and rank<d else ''}
def flat(X,mode):
 if mode==0:return X
 if mode==1:return [Matrix(len(X),X[0].cols,lambda j,k:X[j][i,k]) for i in range(X[0].rows)]
 return [Matrix(len(X),X[0].rows,lambda j,k:X[j][k,i]) for i in range(X[0].cols)]
def basis(M):
 H=Matrix([list(q) for q in M]);I=list(H.T.rref()[1]);return [M[j] for j in I]
for mask in product((0,1),repeat=3):
 L=Matrix.hstack(*[A0[i] for i in range(3) if mask[i]==0]) if 0 in mask else Matrix.zeros(6,0)
 R=Matrix.hstack(*[B0[i] for i in range(3) if mask[i]==1]) if 1 in mask else Matrix.zeros(6,0)
 L=Matrix.hstack(*L.T.nullspace()).T;R=Matrix.hstack(*R.T.nullspace());X=[L*T[i]*R for i in range(7)];assert all(X[j]==Matrix.zeros(L.rows,R.cols) for j in rr)
 Z0={}
 for m in range(3):
  B=basis(flat(X,m));Z0[str(m)]=test(B,6);print(mask,m,{k:v for k,v in Z0[str(m)].items() if k!='charts'},flush=True)
 O[str(mask)]=Z0;Path('C-FMM-651-Ballard-case118-three-rankone-substitution.json').write_text(json.dumps(O,indent=2))
