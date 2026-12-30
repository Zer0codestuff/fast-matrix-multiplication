import NativeFour
import NativePartialTranspose
/-! Native support of a physical point-bank test family scales with
its entire dimension, not just one literal rank-one test. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem colline_reconstruct (a p:P→K) (hp:dotProduct p a=1) (C:Matrix P S K)
    (hC:C∈columnBank (K∙a)) : C=Matrix.vecMulVec a (rowApply p C) := by
  ext i j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hC j)
  have he : (fun i=>C i j)=c • a:=hc.symm
  have hh : rowApply p C j=c := by
    change dotProduct p (fun i=>C i j)=c
    rw [he,dotProduct_smul,hp,smul_eq_mul,mul_one]
  rw [Matrix.vecMulVec_apply,hh]
  have hz:=congrFun he i
  simpa [mul_comm] using hz

theorem native_common_column_support {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (a:P→K) (ha:a≠0) (hcol:E≤columnBank (K∙a)) :
    Fintype.card Q*Module.finrank K E≤G.card := by
  classical
  obtain ⟨i,hi⟩:=exists_nonzero_coord ha
  let p : P→K:=Pi.single i (a i)⁻¹
  have hp:dotProduct p a=1:=by rw [show p=Pi.single i (a i)⁻¹ from rfl,single_dotProduct,inv_mul_cancel₀ hi]
  let R:=rowAggregate E
  let F:E→ₗ[K]R := {
    toFun C:=⟨rowApply p C.val,rowApply_mem_rowBank (K∙a) R C.val
      ⟨hcol C.property,(test_le_doubleBank E C.property).2⟩ p⟩
    map_add' C D:=Subtype.ext (map_add _ _ _)
    map_smul' c C:=Subtype.ext (map_smul _ _ _) }
  have hF : Function.Injective F := by
    intro C D he
    apply Subtype.ext
    have hh := congrArg Subtype.val he
    change rowApply p C.val=rowApply p D.val at hh
    rw [colline_reconstruct a p hp C.val (hcol C.property),
      colline_reconstruct a p hp D.val (hcol D.property),hh]
  have hd:=LinearMap.finrank_le_finrank_of_injective hF
  have hh:=finrank_range_le_card (R:=K) (fun i:↥G=>T.V i.val)
  rw [Fintype.card_coe] at hh
  change Module.finrank K (activeV T G)≤G.card at hh
  exact (Nat.mul_le_mul_left _ hd).trans ((row_mass_to_V h G E hE).trans hh)

theorem native_common_row_support {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (r:S→K) (hr:r≠0) (hrow:∀ C∈E,∀ p,C p∈K∙r) :
    Fintype.card Q*Module.finrank K E≤G.card := by
  let tr := (Matrix.transposeLinearEquiv P S K K).toLinearMap
  let E':=E.map tr
  have hcol:E'≤columnBank (K∙r) := by
    rintro C ⟨D,hD,rfl⟩ p
    exact hrow D hD p
  have he:=native_common_column_support h.reverse.rotate G E'
    (supported_partial_transpose hE) r hr hcol
  rwa [← (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv P S K K).injective E).finrank_eq] at he

#print axioms native_common_column_support
#print axioms native_common_row_support
end M3Native
