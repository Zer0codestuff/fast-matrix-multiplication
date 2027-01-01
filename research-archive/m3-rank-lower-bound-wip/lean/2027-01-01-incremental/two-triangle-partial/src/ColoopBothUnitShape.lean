import ColoopBothZero

/-! Both-unit coloop: exact homogeneous shape and primary branch.
The reflected chart exchanges the two possible nonzero off-core
coordinates; no projective normalization or field characteristic
is silently assumed. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

structure BothUnitShape where
  t2:P.cLeft 2≠0
  r2:P.cRight 2≠0
  t0:P.cLeft 0= -D.C.x 1*P.cLeft 2
  r1:P.cRight 1-P.cRight 0= -D.C.x 5*P.cRight 2
  prod:P.cLeft 1*P.cRight 0=0
  activeEither:P.cRight 0≠0∨P.cLeft 1≠0

theorem bothunit_coloop_shape (hmax:AtomBound6 (K:=K)) (h:D.VColoop i)
    (hx1:D.C.x 1≠0) (hx5:D.C.x 5≠0):Nonempty P.BothUnitShape:=by
  classical
  obtain ⟨hb0,ht2,hr2,ht0,hr1⟩:=P.both_unit_coloop_normal hx1 hx5 (D.VColoop_starW_ne i h) (D.VColoop_starU_ne hmax i h) h
  change P.cLeft 1*P.cRight 0=0 at hb0
  change P.cLeft 2≠0 at ht2
  change P.cRight 2≠0 at hr2
  change P.cLeft 0= -D.C.x 1*P.cLeft 2 at ht0
  change P.cRight 1-P.cRight 0= -D.C.x 5*P.cRight 2 at hr1
  have hta:P.cLeft 0+D.C.x 1*P.cLeft 2=0:=by linear_combination ht0
  have hra:-P.cRight 0+P.cRight 1+D.C.x 5*P.cRight 2=0:=by linear_combination hr1
  have hactive:P.cRight 0≠0∨P.cLeft 1≠0:=by
    by_contra hn
    push_neg at hn
    have hrsol:P.cRight 1+D.C.x 5*P.cRight 2=0:=by simpa [hn.1] using hra
    apply P.coloopKnown_small_false {6,10} (by decide)
    intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hta,hra,hrsol,hn.1,hn.2] at hk ⊢
  exact ⟨⟨ht2,hr2,ht0,hr1,hb0,hactive⟩⟩

namespace BothUnitShape
variable {P} (S:P.BothUnitShape)

include S in
theorem t0_ne (hx1:D.C.x 1≠0):P.cLeft 0≠0:=by rw [S.t0];exact mul_ne_zero (neg_ne_zero.mpr hx1) S.t2

include S in
theorem primary_t1_zero (hr0:P.cRight 0≠0):P.cLeft 1=0:=(mul_eq_zero.mp S.prod).resolve_right hr0

include S in
theorem primary_r1_ne (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):P.cRight 1≠0:=by
  classical
  intro hr1
  have ht1:=S.primary_t1_zero hr0
  have hta:P.cLeft 0+D.C.x 1*P.cLeft 2=0:=by linear_combination S.t0
  have hra:-P.cRight 0+P.cRight 1+D.C.x 5*P.cRight 2=0:=by linear_combination S.r1
  have hrsol:-P.cRight 0+D.C.x 5*P.cRight 2=0:=by simpa [hr1] using hra
  apply P.coloopKnown_small_false {0,5,10} (by decide)
  intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hta,hra,hrsol,ht1,hr1] at hk ⊢

include S in
theorem primary_support (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    P.coloopSupport=oldKnownSet {0,5,6,10} {i}:=by
  classical
  have ht0:=S.t0_ne hx1
  have ht1:=S.primary_t1_zero hr0
  have hr1:=S.primary_r1_ne hx1 hr0
  have hta:P.cLeft 0+D.C.x 1*P.cLeft 2=0:=by linear_combination S.t0
  have hra:-P.cRight 0+P.cRight 1+D.C.x 5*P.cRight 2=0:=by linear_combination S.r1
  rw [P.coloopSupport_eq]
  have he:P.coloopKnownSupport={0,5,6,10}:=by
    ext k;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,ht0,ht1,S.t2,hr0,hr1,S.r2,hta,hra]
  rw [he]

end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.bothunit_coloop_shape
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_t1_zero
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_support
end M3TwoTriangle
