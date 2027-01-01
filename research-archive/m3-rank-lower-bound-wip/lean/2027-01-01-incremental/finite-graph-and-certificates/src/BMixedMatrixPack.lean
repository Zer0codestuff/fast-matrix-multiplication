import BZeroAlgebraPack


/- SOURCE R09MixedMatrix.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
/-- Both incoming R-support pencils are unchanged in the final mixed
corner (P=1,u=v=0,w=1-R). These are the exact cyclic three slice matrices. -/
def mixedMatrixA (q r a b c d e f:K):Matrix (Fin 6) (Fin 6) K:=
  fun i j=>zeroMatrix 1 q r a b c d e f i j +
    (if j=1 then if i=3 then (1-r)*(c+f) else if i=0 then (q-1)*(1-r)*(c+f) else 0 else 0)

def mixedMatrixB (p q a b c d e f:K):Matrix (Fin 6) (Fin 6) K:=
  fun i j=>zeroMatrix p q 1 a b c d e f i j +
    (if i=1∧(j=2∨j=5) then -(q-1)*((p-1)*a+d) else 0)

def mixedMatrixC (p r a b c d e f:K):Matrix (Fin 6) (Fin 6) K:=
  fun i j=>zeroMatrix p 1 r a b c d e f i j +
    (if i=2∨i=5 then if j=3 then -(p-1)*b else if j=0 then (r-1)*(-(p-1)*b) else 0 else 0)

/-- The five possible rank-two directions in B are all isolated. -/
def MixedBRankClass (p q a b c d e f:K):Prop:=
  (a=0∧b=0∧c=0∧e=0∧f=(q-1)*d) ∨
  (b=0∧c=0∧d=-(p-1)*a∧e=0∧f=0) ∨
  (a=0∧c=b∧d=0∧e=0∧f=0) ∨
  (a=0∧p*c=(p-1)*b∧d=0∧e=0∧f=0) ∨
  (a=0∧b=0∧c=0∧d=e∧f=q*e)

/-- The C rank-two locus consists of R, its intersecting L' pencil, and
one extra ray. The L' conditions are literal coordinates, no division. -/
def MixedCRankClass (p a b c d e f:K):Prop:=
  (b=0∧c=0∧e=0∧f=0) ∨
  (c=0∧d=-(p-1)*a∧e=-(p-1)*b∧f=0) ∨
  (a=0∧b=0∧c=0∧d=e∧f=e)

theorem mixedB_span (p q a b c d e f:K) (h:(mixedMatrixB p q a b c d e f).rank≤2)
    (hn:d-e≠0∨q*e-f≠0):∀j,∃u t:K,∀i,
      mixedMatrixB p q a b c d e f i j=u*mixedMatrixB p q a b c d e f i 0+t*mixedMatrixB p q a b c d e f i 3:=by
  rcases hn with hD|hE
  · apply rank_two_span_pair _ h 3 5 0 3
    simpa [mixedMatrixB,zeroMatrix] using
      neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hD) (neg_ne_zero.mpr hD))
  · apply rank_two_span_pair _ h 0 2 0 3
    simpa [mixedMatrixB,zeroMatrix] using
      neg_ne_zero.mpr (mul_ne_zero hE hE)

theorem mixedC_span (p r a b c d e f:K) (hr:r≠0) (h:(mixedMatrixC p r a b c d e f).rank≤2)
    (hn:d-e≠0∨e-f≠0):∀j,∃u t:K,∀i,
      mixedMatrixC p r a b c d e f i j=u*mixedMatrixC p r a b c d e f i 0+t*mixedMatrixC p r a b c d e f i 3:=by
  rcases hn with hD|hE
  · apply rank_two_span_pair _ h 3 4 0 3
    simpa [mixedMatrixC,zeroMatrix] using
      neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero hr hD))
  · apply rank_two_span_pair _ h 0 1 0 3
    simpa [mixedMatrixC,zeroMatrix] using
      neg_ne_zero.mpr (mul_ne_zero hE (mul_ne_zero (neg_ne_zero.mpr hr) hE))
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedB_span
#print axioms M3Graph.R09Loc.mixedC_span
