#!/usr/bin/env python3
import json, random
import sympy as s
from itertools import product
rng=random.Random(1912)
counts={}
def ok(a,b):
    assert bool(b),a
    counts[a]=counts.get(a,0)+1
def mat(m,n): return s.Matrix(m,n,[rng.randrange(-2,3) for _ in range(m*n)])
def norm2(X): return sum(t*t for t in X)
for m,d in [(2,5),(5,2),(3,7),(7,3),(4,4)]:
  for h in range(min(m,d)+1):
    for r in [0,1,2]:
      Z=mat(m,h)*mat(h,d); E=mat(m,r)*mat(r,d); N=Z+E
      F=s.diag(*[s.Rational(32+rng.randrange(2),32) for i in range(m)]); D=F*F
      A=Z.T*D*Z; B=F*Z*Z.T*F
      p=A.charpoly().all_coeffs(); q=B.charpoly().all_coeffs()
      rk=Z.rank(); ok('nonzero_actual_gram_spectra',p[:rk+1]==q[:rk+1])
      ok('rank_both_grams',A.rank()==B.rank()==rk)
      H=N.T*D*N-A
      ok('literal_covariance_difference',H==Z.T*D*E + E.T*D*N)
      ok('rank_change',H.rank()<=2*E.rank())
      for k in range(1,d):
        X=mat(d,k)
        if X.rank()!=k: continue
        P=X*(X.T*X).inv()*X.T
        lo=norm2(Z*(s.eye(d)-P)); hi=norm2(F*Z*(s.eye(d)-P))
        ok('literal_weighted_projector_cost',lo<=hi<=s.Rational(9,8)*lo)
      if rk:
        ids=Z.T.rref()[1]; V=Z[list(ids),:]; L=Z*V.T*(V*V.T).inv(); G=V*V.T; Hs=L.T*D*L
        ok('metric_smoothed_exact', A==V.T*Hs*V and V*A*V.T==G*Hs*G)
        ok('rank_metric',Hs.rank()==rk)
# Short grid explicit scalar relative perturbation when positive labels known.
for a,b,h in product(range(1,9),range(0,8),[s.Rational(1,128),s.Rational(1,512)]):
    if a<=b: continue
    gamma=s.Rational(a-b,a)
    if gamma<4*h: continue
    # Worst independent endpoint decrease; monotone relative label order suffices.
    aa=(1-h)*a; bb=b
    ok('worst_gap_grid_transfer',(aa-bb)/aa>=gamma/2)
print(json.dumps({'exact_counts':counts,'total':sum(counts.values()),'status':'PASS'},sort_keys=True,indent=2))
