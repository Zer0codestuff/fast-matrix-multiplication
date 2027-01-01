import SecondResponseBudget
/-! When l=5 and the mask square has rank six, the native response
map exhausts its entire allowed span. Every literal W-column is then
in the rank-one fibre of the actual response space, not merely an
abstract surrogate. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

noncomputable def secondEvalForm (Z:Submodule K (I→K)) (i:I) : Z→ₗ[K]K :=
  (LinearMap.proj i).comp Z.subtype

noncomputable def responseWordEmbed {Z:Type*} [AddCommGroup Z] [Module K Z]
    (b:Z→ₗ[K]K) : (S→K)→ₗ[K](Z→ₗ[K](S→K)) where
  toFun w := {
    toFun z := b z • w
    map_add' x y := by rw [map_add,add_smul]
    map_smul' c z := by rw [map_smul,smul_smul]; rfl }
  map_add' w w' := by ext z s; simp [smul_add]
  map_smul' c w := by ext z s; simp [smul_smul,mul_comm] <;> ring

noncomputable def responseFibre {Z:Type*} [AddCommGroup Z] [Module K Z]
    (R:Submodule K (Z→ₗ[K](S→K))) (b:Z→ₗ[K]K) : Submodule K (S→K) :=
  R.comap (responseWordEmbed b)

theorem MatrixTape.BrentExact.secondResponse_exact_range [DecidableEq P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta:Q→K)
    (he : Fintype.card P * Module.finrank K (h.secondResponseSpace eta) +
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=Fintype.card I) :
    (combinedColumns (P:=P) (h.secondResponseSpace eta)).range=(T.secondSpanMap eta).range := by
  let R:=h.secondResponseSpace eta
  let g:=combinedColumns (P:=P) R
  have hle : g.range≤(T.secondSpanMap eta).range := by
    rintro w ⟨x,rfl⟩
    exact Submodule.sum_mem _ (fun p hp=>h.outerResponse_mem_secondSpan eta (Pi.single p 1) (x p))
  letI : Module.Free K R := Module.Free.of_divisionRing K R
  letI : ∀ p:P, Module.Free K R := fun _=>Module.Free.of_divisionRing K R
  have hpi : Module.finrank K (P→R)=Fintype.card P*Module.finrank K R := by
    rw [Module.finrank_pi_fintype (R:=K) (ι:=P) (M:=fun _=>R)];simp
  have hdg : Module.finrank K g.range = Fintype.card P*Module.finrank K R :=
    (LinearMap.finrank_range_of_inj (f:=g) (combinedColumns_injective R)).trans hpi
  have hk:=Submodule.finrank_mono (h.mask_square_le_secondSpan_ker eta)
  have hd:=LinearMap.finrank_range_add_finrank_ker (T.secondSpanMap eta)
  rw [Module.finrank_fintype_fun_eq_card] at hd
  apply Submodule.eq_of_le_of_finrank_le hle
  change Fintype.card P * Module.finrank K R + _ = _ at he
  omega

theorem MatrixTape.secondSpanMap_single
    (T : MatrixTape K P Q S I) (eta:Q→K) (i:I) [DecidableEq I]
    (z:T.secondZ eta) : T.secondSpanMap eta (Pi.single i (1:K)) z=z.val i•T.W i := by
  change (∑ j,(((Pi.single i (1:K):I→K) j)*z.val j)•T.W j)=_
  simp [Pi.single_apply,ite_mul,apply_ite]

theorem MatrixTape.BrentExact.W_columns_in_exact_response_fibre
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta:Q→K)
    (he : Fintype.card P * Module.finrank K (h.secondResponseSpace eta) +
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=Fintype.card I)
    (i:I) (p:P) :
    (fun s=>T.W i s p)∈responseFibre (h.secondResponseSpace eta) (secondEvalForm (T.secondZ eta) i) := by
  classical
  let R:=h.secondResponseSpace eta
  let w:=T.secondSpanMap eta (Pi.single i (1:K))
  have hw : w∈(T.secondSpanMap eta).range := ⟨_,rfl⟩
  rw [← h.secondResponse_exact_range eta he] at hw
  obtain ⟨x,hx⟩:=hw
  have hEq : responseWordEmbed (secondEvalForm (T.secondZ eta) i) (fun s=>T.W i s p) = (x p).val := by
    ext z s
    have hh := congrArg (fun f:T.secondZ eta→ₗ[K]Matrix S P K=>f z s p) hx
    rw [combinedColumns_apply] at hh
    change (x p).val z s=w z s p at hh
    rw [show w z = z.val i•T.W i from T.secondSpanMap_single eta i z] at hh
    exact hh.symm
  change responseWordEmbed _ _ ∈ R
  rw [hEq]
  exact (x p).property

#print axioms MatrixTape.BrentExact.secondResponse_exact_range
#print axioms MatrixTape.BrentExact.W_columns_in_exact_response_fibre
end M3Foundation
