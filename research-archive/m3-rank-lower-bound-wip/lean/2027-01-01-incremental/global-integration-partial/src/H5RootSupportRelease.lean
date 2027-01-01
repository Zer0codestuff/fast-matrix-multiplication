import FoundationIntegration
import OffDiagonalConic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Native rank-one root release. Killing the ordinary held bank
and (optionally) one exceptional extra U group leaves only the own
high group, whose U's are proportional. Two independent projected
native outputs then contradict exact Brent, without any extremal
rank-sum hypothesis. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation
variable {F I X:Type*} [Field F] [Fintype I] [AddCommGroup X] [Module F X] [Module.Finite F X]

 theorem native_CB_sum
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (C B:MatThree F):∑i,(T.beta B i*T.gamma C i) • T.U i=C*B := by
  exact h.rotate.mul_eq B C

theorem root_support_own_line_impossible
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (C:MatThree F) (B:Fin 2→MatThree F)
    (pi:MatThree F→ₗ[F]X) (v:X)
    (hRank:LinearIndependent F (fun j=>pi (C*B j)))
    (hGroup:∀i,∀j:Fin 2,(T.beta (B j) i*T.gamma C i) • pi (T.U i)∈F∙v):False := by
  have hline(j:Fin 2):pi (C*B j)∈F∙v:=by
    rw [←native_CB_sum T h C (B j),map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ (fun i _=>hGroup i j)
  have hspan:Submodule.span F (Set.range fun j=>pi (C*B j))≤F∙v:=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hline j)
  have h:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hRank,Fintype.card_fin] at h
  by_cases hv:v=0
  · rw [hv,Submodule.span_zero_singleton,finrank_bot] at h
    omega
  · rw [finrank_span_singleton hv] at h
    omega

theorem root_support_projected_test_release
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (C:MatThree F) (B:Fin 2→MatThree F)
    (pi:MatThree F→ₗ[F]X) (v:X) (ordinary extra own:Finset I)
    (hRank:LinearIndependent F (fun j=>pi (C*B j)))
    (hsupport:∀i,T.gamma C i≠0→i∈ordinary∨i∈extra∨i∈own)
    (hOrd:∀i∈ordinary,∀j,T.beta (B j) i=0)
    (hExtra:∀i∈extra,pi (T.U i)=0)
    (hOwn:∀i∈own,pi (T.U i)∈F∙v):False := by
  apply root_support_own_line_impossible T h C B pi v hRank
  intro i j
  by_cases hi:T.gamma C i=0
  · simp [hi]
  rcases hsupport i hi with ho|he|hn
  · simp [hOrd i ho]
  · simp [hExtra i he]
  · exact Submodule.smul_mem _ _ (hOwn i hn)

set_option pp.fullNames true
#print axioms native_CB_sum
#print axioms root_support_own_line_impossible
#print axioms root_support_projected_test_release
end M3Integration
