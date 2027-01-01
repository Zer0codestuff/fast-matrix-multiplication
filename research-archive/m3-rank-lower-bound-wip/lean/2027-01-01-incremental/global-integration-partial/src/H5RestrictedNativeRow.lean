import H5RootSupportRelease
import MovingResponseGeometry
import TangentNativeSandwich

/-! Keep the generic source and the actual native tests fixed.
Restrict a different physical input to a binary plane. One
proportional held U-group cannot produce nonzero rank-one
response: the native row of C B has rank either zero or two. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def restrictedRowPair (p:Fin 3→F) (x:Fin 2→Fin 3→F):MatThree F→ₗ[F](Fin 2→F) where
  toFun U j:=dotProduct p (U.mulVec (x j))
  map_add' U V:=by funext j;simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' c U:=by funext j;simp [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem restricted_native_row_zero
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (C:MatThree F) (p:Fin 3→F) (x:Fin 2→Fin 3→F) (hx:LinearIndependent F x)
    (U:MatThree F) (G:Finset I) (u:I→F)
    (hU:∀i∈G,T.U i=u i • U)
    (hOff:∀i∉G,T.gamma C i=0∨restrictedRowPair p x (T.U i)=0):
    p ᵥ* C=0 := by
  by_contra hn
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hn
  let y:Fin 3→F:=((p ᵥ* C) k)⁻¹ • Pi.single k 1
  have hy:dotProduct (p ᵥ* C) y=1:=by
    simp [y,dotProduct_smul,dotProduct_single_one,smul_eq_mul,hk]
  choose r hr using fun j:Fin 2=>independent_probe_surjective x hx (Pi.single j (1:F))
  let B:Fin 2→MatThree F:=fun j=>Matrix.vecMulVec y (r j)
  let π:=restrictedRowPair p x
  have hRank:LinearIndependent F (fun j=>π (C*B j)):=by
    have he:∀j,π (C*B j)=Pi.single j 1:=by
      intro j
      funext k
      change dotProduct p ((C*Matrix.vecMulVec y (r j)).mulVec (x k))=_
      rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mulVec,dotProduct_smul]
      have hcy:dotProduct p (C.mulVec y)=1:=by rw [Matrix.dotProduct_mulVec];exact hy
      rw [hcy,op_smul_eq_smul,smul_eq_mul,mul_one,dotProduct_comm]
      exact congrFun (hr j) k
    simp_rw [he]
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hh:=congrFun hg i
    simpa [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite] using hh
  apply root_support_own_line_impossible T h C B π (π U) hRank
  intro i j
  by_cases hi:i∈G
  · rw [hU i hi,map_smul,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rcases hOff i hi with h0|h0
    · simp [h0]
    · change (T.beta (B j) i*T.gamma C i) • restrictedRowPair p x (T.U i)∈_
      rw [h0,smul_zero]
      exact Submodule.zero_mem _

theorem restricted_native_group_nonzero
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.IsMinimal)
    (C:MatThree F) (G:Finset I) (U:MatThree F) (u:I→F)
    (hU:∀i∈G,T.U i=u i • U)
    (hNZ:∃i∈G,T.gamma C i≠0):
    ∃ B:MatThree F,(∑i∈G,T.beta B i*T.gamma C i*u i)≠0 := by
  by_contra hn
  push Not at hn
  let c:I→F:=fun i=>if i∈G then T.gamma C i else 0
  have hsum(q s:Fin 3):∑i∈G,T.V i q s*T.gamma C i*u i=0:=by
    let B:MatThree F:=Matrix.vecMulVec (Pi.single s 1) (Pi.single q 1)
    have hh:=hn B
    have he(i:I):T.beta B i=T.V i q s:=by
      change T.beta (Matrix.vecMulVec (Pi.single s 1) (Pi.single q 1)) i=T.V i q s
      rw [beta_probe_outer,single_dotProduct,one_mul,Matrix.mulVec_single_one]
      rfl
    simpa [he] using hh
  have hz:=h.held_pair_no_relation c (by
    intro p q q' s
    have he:(∑i,c i*(T.U i p q*T.V i q' s))=
        U p q*(∑i∈G,T.V i q' s*T.gamma C i*u i):=by
      rw [Finset.mul_sum]
      trans ∑i∈G,c i*(T.U i p q*T.V i q' s)
      · symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp [c,hi]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [c,hi,hU i hi,Matrix.smul_apply,smul_eq_mul]
        ring
    rw [he,hsum,mul_zero])
  obtain ⟨i,hi,hi0⟩:=hNZ
  exact hi0 (by simpa [c,hi] using hz i)

theorem restricted_native_isolated_group_killed
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.IsMinimal)
    (C:MatThree F) (p:Fin 3→F) (x:Fin 2→Fin 3→F) (hx:LinearIndependent F x)
    (U:MatThree F) (G:Finset I) (u:I→F)
    (hU:∀i∈G,T.U i=u i • U)
    (hOff:∀i∉G,T.gamma C i=0∨restrictedRowPair p x (T.U i)=0)
    (hNZ:∃i∈G,T.gamma C i≠0):
    restrictedRowPair p x U=0 := by
  have hRow:=restricted_native_row_zero T h.1 C p x hx U G u hU hOff
  obtain ⟨B,hB⟩:=restricted_native_group_nonzero T h C G U u hU hNZ
  let π:=restrictedRowPair p x
  have hz:π (C*B)=0:=by
    funext j
    change dotProduct p ((C*B).mulVec (x j))=0
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,hRow,zero_dotProduct]
  have hh:=congrArg π (native_CB_sum T h.1 C B)
  rw [map_sum,hz] at hh
  simp only [map_smul] at hh
  have he:(∑i,(T.beta B i*T.gamma C i) • π (T.U i))=
    (∑i∈G,T.beta B i*T.gamma C i*u i) • π U:=by
    rw [Finset.sum_smul]
    trans ∑i∈G,(T.beta B i*T.gamma C i) • π (T.U i)
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rcases hOff i hi with h0|h0
      · simp [h0]
      · change (T.beta B i*T.gamma C i) • restrictedRowPair p x (T.U i)=0
        rw [h0,smul_zero]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hU i hi,map_smul,smul_smul]
  rw [he] at hh
  exact (smul_eq_zero.mp hh).resolve_left hB

set_option pp.fullNames true
#print axioms restrictedRowPair
#print axioms restricted_native_row_zero
#print axioms restricted_native_group_nonzero
#print axioms restricted_native_isolated_group_killed
end M3Integration
