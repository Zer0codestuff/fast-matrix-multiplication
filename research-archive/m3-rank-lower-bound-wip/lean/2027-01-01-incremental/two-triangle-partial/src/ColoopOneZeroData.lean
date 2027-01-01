import ColoopBothZero

/-! One-zero shear coloop has the exact support-five pattern of the
audited plane-eight argument. Universal no-support-six removes the
old shared-diagonal subtotal from its coefficient normalization. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

structure OneZeroShape where
  t0:P.cLeft 0=0
  t1:P.cLeft 1≠0
  t2:P.cLeft 2≠0
  r0:P.cRight 0=0
  r1:P.cRight 1≠0
  r2:P.cRight 2≠0
  ray:P.cRight 1+D.C.x 5*P.cRight 2=0
  support:P.coloopSupport=oldKnownSet {1,6,9,10} {i}

theorem onezero_coloop_shape (hmax:AtomBound6 (K:=K)) (h:D.VColoop i)
    (hx1:D.C.x 1=0) (hx5:D.C.x 5≠0):Nonempty P.OneZeroShape:=by
  classical
  have ht:=D.VColoop_tops_zero hmax i h
  have hM:=P.doubleTop_zero_of_topzero (Or.inl ht.1)
  have he:P.B.val=dyad P.cLeft P.cRight:=P.outer
  rw [he,hx1] at hM
  obtain ⟨hb0,hb1,hb2,hb3⟩:=doubleTop_zero_dyad 0 (D.C.x 5) P.cLeft P.cRight hM
  have hW:=P.coloopStar_col_nonzero h
  have hU:=P.coloopStar_row_nonzero hmax h
  have ht0:P.cLeft 0=0:=by
    by_contra ht0
    have hb01:P.cRight 1-P.cRight 0=0:=(mul_eq_zero.mp (by simpa using hb1)).resolve_left ht0
    have hb2':D.C.x 5*P.cRight 2=0:=by
      have hh: P.cRight 1-P.cRight 0+D.C.x 5*P.cRight 2=0:=(mul_eq_zero.mp hb2).resolve_left ht0
      rwa [hb01,zero_add] at hh
    have hr2: P.cRight 2=0:=(mul_eq_zero.mp hb2').resolve_left hx5
    have he:P.cRight 0-P.cRight 1=0:=by linear_combination -hb01
    exact (hU.resolve_left (by simp [he])) hr2
  have ht2:P.cLeft 2≠0:=hW.resolve_left (by simp [ht0])
  have ht1:P.cLeft 1≠0:=by
    intro ht1
    apply P.coloopKnown_small_false {5,6} (by decide)
    intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,ht0,ht1,ht2] at hk ⊢
  have hr0:P.cRight 0=0:=(mul_eq_zero.mp hb0).resolve_left ht1
  have hr1:P.cRight 1≠0:=by
    intro hr1
    apply P.coloopKnown_small_false {4,9,10} (by decide)
    intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,ht0,ht1,ht2,hr0,hr1] at hk ⊢
  have hr2:P.cRight 2≠0:=by
    intro hr2
    apply P.coloopKnown_small_false {1,4,6} (by decide)
    intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,ht0,ht1,ht2,hr0,hr1,hr2] at hk ⊢
  have hrel:P.cRight 1+D.C.x 5*P.cRight 2=0:=by
    by_contra h4
    apply P.coloopKnown_five_false {1,4,6,9,10} (by decide)
    ext k;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,ht0,ht1,ht2,hr0,hr1,hr2,h4]
  refine ⟨⟨ht0,ht1,ht2,hr0,hr1,hr2,hrel,?_⟩⟩
  rw [P.coloopSupport_eq]
  have hk:P.coloopKnownSupport={1,6,9,10}:=by
    ext k;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,ht0,ht1,ht2,hr0,hr1,hr2,hrel]
  rw [hk]

end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.onezero_coloop_shape
end M3TwoTriangle
