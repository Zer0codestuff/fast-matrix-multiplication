#!/usr/bin/env python3
"""Exact finite identities for the actual three-sketch decoder, not a random-tail proof."""
import json, random
import sympy as s
from itertools import product
rng=random.Random(827510)
counts={}
def ok(label,b):
    assert bool(b),label
    counts[label]=counts.get(label,0)+1
def mat(m,n):
    return s.Matrix(m,n,[rng.randrange(-2,3) for _ in range(m*n)])
def norm2(X): return sum(t*t for t in X)
def proj(X): return X*X.pinv()
for m,n in [(2,3),(3,2),(3,4),(4,3),(4,4)]:
  for h in range(min(m,n)+1):
    for r in [0,1,2]:
      for rep in range(2):
        M=mat(m,h)*mat(h,n); E=mat(m,r)*mat(r,n); N=M+E
        Mp=M.pinv(); Np=N.pinv()
        B=-Np*E*Mp+Np*Np.T*E.T*(s.eye(m)-M*Mp)+(s.eye(n)-Np*N)*E.T*Mp.T*Mp
        ok('literal_rectangular_pseudoinverse_identity',Np-Mp==B)
        ok('literal_rank_lipschitz', (Np-Mp).rank()<=3*E.rank())
        ok('all_penrose',M*Mp*M==M and Mp*M*Mp==Mp and (M*Mp).T==M*Mp and (Mp*M).T==Mp*M)
        if N.rank()!=M.rank(): ok('rank_changing_case',True)
        if E.rank()==0: ok('zero_update',Np==Mp)
for n,d,l,m,j in [(4,5,3,3,4),(5,4,4,2,3),(4,5,5,3,2),(3,3,2,4,2)]:
  for h in range(0,min(n,d)+1):
    for rep in range(3):
      A=mat(n,h)*mat(h,d); S=mat(l,n); T=mat(m,n); R=mat(d,j)
      if rep==0: E=s.zeros(n,d)
      elif rep==1: E=mat(n,1)*mat(1,d)
      else: E=-A
      Y=S*A; C=T*A*R; D=Y*R; Z=C*D.pinv()*Y
      A1=A+E; Y1=S*A1; C1=T*A1*R; D1=Y1*R; Z1=C1*D1.pinv()*Y1
      ok('actual_all_three_bank_deltas',Y1-Y==S*E and C1-C==T*E*R and D1-D==S*E*R)
      ok('actual_decoded_rank_change', (Z1-Z).rank()<=5*E.rank())
      ok('actual_covariance_rank_change',(Z1.T*Z1-Z.T*Z).rank()<=10*E.rank())
      ok('decoder_row_span',Z*(s.eye(d)-proj(Y.T))==s.zeros(m,d))
      if Y.rank()>0:
        inds=(Y.T).rref()[1]; V=Y[list(inds),:]; L=Y*V.T*(V*V.T).inv()
        ok('physical_row_factor',Y==L*V)
        ok('small_core_decoder',Z==C*D.pinv()*L*V)
        if D.rank()==Y.rank():
          B=T*A; P=proj(Y.T); N=B*(s.eye(d)-P)
          # Full-row Gram reverse order using unnormalized row basis V.
          J=V*R; Jp=J.pinv()
          ok('literal_reverse_order',(L*J).pinv()==Jp*L.pinv())
          ok('decoder_residual_formula',Z-B*P==N*R*Jp*V)
          ok('physical_external_orthogonality',(B*P)*N.T==s.zeros(m))
          if N==s.zeros(m,d): ok('exact_rowspan_branch',Z==B)
          if Z.rank()>0:
            # Exact physical within-Q and arbitrary padded-space norm comparisons.
            k=min(d-1,max(1,Y.rank()-1)); Q=V[:k,:].T
            P0=proj(Q); ok('projector_inside_rows',P*P0==P0)
            ok('exact_cost_split',norm2(B*(s.eye(d)-P0))==norm2(B*P*(s.eye(d)-P0))+norm2(N))
        F=s.diag(*[s.Rational(16+rng.randrange(3),16) for _ in range(d)])
        W=V*F; G=W*W.T; K=C*D.pinv()*L; H=K.T*K; b=B0= W.T*H*W
        ok('actual_metric_covariance',B0==F*Z.T*Z*F)
        ok('similar_generalized_action',B0*W.T==W.T*H*G)
        ok('exact_metric_form',W*B0*W.T==G*H*G)
        u=mat(V.rows,1); v=mat(V.rows,1)
        ok('gram_inner_products',(W.T*u).dot(W.T*v)==(u.T*G*v)[0])
        ok('physical_pullback_without_long_frame',F.inv()*W.T*u==V.T*u)
        if u!=s.zeros(V.rows,1):
          pu=proj(W.T*u); pv=proj(V.T*u)
          ok('projector_metric_formula',pu==W.T*u*(u.T*G*u).inv()*u.T*W)
          ok('physical_pullback_projector',proj(F.inv()*W.T*u)==pv)
        den=s.ilcm(*[t.q for t in B0]+[1]); Bint=den*B0
        h0=Bint.rank(); ok('integer_covariance',all(t.q==1 for t in Bint))
        if h0>0:
          coeff=Bint.charpoly().all_coeffs()[h0]
          ok('positive_integer_eigenproduct',(-1)**h0*coeff>=1)
          ok('rank_small_metric',H.rank()==h0)
# Actual low-rank comparator with deliberately orthogonal left/right banks and a simple exact sign sketch.
for a,b in product([1,2,4],[s.Rational(1,8),s.Rational(1,32),s.Rational(1,128)]):
    A=s.diag(a,a+1,b,b/2)
    U=s.eye(4)[:,:2]; B=A-U*U.T*A
    S=s.Matrix([[1,1,1,-1],[1,-1,-1,1],[1,1,-1,1],[1,-1,1,-1]])
    X=U*(S*U).pinv()*S*A
    ok('physical_comparator_squared_identity',norm2(A-X)==norm2(B)+norm2((S*U).pinv()*S*B))
    ok('comparator_row_span',X*(s.eye(4)-proj((S*A).T))==s.zeros(4))
    ok('exact_comparator_pass',norm2(A-X)==norm2(B))
# Rational scalar constants in the deterministic error transfers (root normalized tail <=sqrt(2)).
for j in range(1,129):
    alpha=s.Rational(j,65536)
    ok('squared_transfer_constant',(s.Rational(3,2)+5*alpha)**2-s.Rational(9,4)<=16*alpha)
    ok('pcp_final_relative',((1+alpha)**2+16*alpha)/(1-alpha)<=1+256*alpha)
    ok('relative_congruence_budget',(1+alpha/4)**2<=1+alpha)
print(json.dumps({'exact_counts':counts,'total':sum(counts.values()),'status':'PASS'},sort_keys=True,indent=2))
