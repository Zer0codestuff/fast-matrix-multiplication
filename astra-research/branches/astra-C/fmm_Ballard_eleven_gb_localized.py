"""Finite DB of projected low-rank slice loci, exact projective charts over Q."""
from pathlib import Path
import signal
H=Path('fmm_Ballard_eleven_rank2_slice_cuts.py').read_text();i=H.index('\nJ=[]\nfor j,mask');SEARCHMAIN=H[i:];exec(H[:i]);
from sympy import symbols,Poly, groebner, Matrix, factor_list
from math import prod
from itertools import permutations,combinations_with_replacement
S=Path('fmm_Ballard_ten_degree45_slice_locus.py').read_text();exec(S[S.index('def classify('):S.index('\n\nO={}')]);a.cap=70
S=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text();exec(S[S.index('def determinant_coeffs('):S.index('\nO=[];tries=0')]);
S=Path('fmm_Ballard_ten_cauchy_binet_slice_power.py').read_text();exec(S[S.index('def pp('):S.index('\ndef coeff(')]);
_registry=json_loads=__import__('json').loads(Path('C-FMM-717-Ballard-eleven-union-registry.json').read_text());hidden|=set(I)-set(_registry['remaining_reps'])
for w in __import__('json').loads(Path('C-FMM-711-Ballard-eleven-rank2-slices.json').read_text()):
 if w['certificate']:hidden.add(w['mask'])

class Timeup(Exception):pass
def defeat(sig,frame):raise Timeup()
signal.signal(signal.SIGALRM,defeat)

def candidate_locus(S,k):
 n,b,c=S.shape;G,mon,loc=determinant_coeffs(S.transpose(1,2,0),k);G=np.array(G,dtype='int64');rr=pp(nmod_mat(G.shape[1],G.shape[0],(G.T.ravel()%MOD).tolist(),MOD).rref()[0]);
 if not rr:return None
 X=symbols('a:'+str(n));E=[prod(X[j] for j in v) for v in mon];F=[sum(int(q)*m for q,m in zip(g,E) if q) for g in G[rr]];D=[];out=[]
 for j in range(n):
  c0={X[i]:int(i==j) for i in range(j+1)};Z=[g.xreplace(c0).expand() for g in F];Y,calls=classify(Z,X[j+1:]);out.append(dict(chart=j,strata=Y,calls=calls))
  for w in Y:
   # An unresolved chart contributes its full affine coordinate span (except
   # safe substitutions already performed). This overestimate may still close.
   from sympy import sympify
   x=Matrix([sympify(w['subs'].get(str(z),str(c0.get(z,z)))) for z in X]);V={symbols(v):0 for v in w['vars']};
   if any(Poly(f,*list(V)).total_degree()>1 for f in x if V):
    return None
   D.append(x.subs(V));D.extend(x.diff(y) for y in V)
  H0=Matrix.hstack(*D) if D else Matrix.zeros(n,0);r=H0.rank()
  if r==n:return None
 return dict(minor_size=k,span_upper=r,minor_ids=rr,charts=out)

old_lower=lower;gbcap=0;last=0

def lower(T,g,rng):
 global gbcap
 h=old_lower(T,g,rng)
 if h or gbcap>=12:return h
 for m in sorted(range(3),key=lambda j:-T.shape[j]):
  n=T.shape[m];k=g-n+1
  if n>6 or n<3 or k<2 or k>3:continue
  S=np.moveaxis(T,m,0);b,c=S.shape[1:];
  if min(b,c)<k:continue
  gbcap+=1
  signal.setitimer(signal.ITIMER_REAL,1.5)
  try:
   o=candidate_locus(S,k)
   if o:return dict(mode=m,test='affine-rank-locus',**o,bound=g)
  except Timeup:pass
  finally:signal.setitimer(signal.ITIMER_REAL,0)

exec(SEARCHMAIN.replace(' s,c=solve(', ' s,c=solve(').replace(' ids=[i for i in range(23) if mask>>i&1];',' gbcap=0;ids=[i for i in range(23) if mask>>i&1];').replace("'counts':c","'counts':c"))
