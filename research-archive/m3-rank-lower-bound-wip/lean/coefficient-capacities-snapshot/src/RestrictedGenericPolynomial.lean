import RestrictedGenericMask
import MMRank.MatrixSubspaceGeneric
/-! Simultaneous generic finite linear and polynomial avoidance for
the restricted conductor. The polynomial guard includes projective
coincidence of matrix evaluations. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor
variable {K P Q S I J : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem exists_avoid_with_polynomial [Infinite K] [Fintype J]
    (H:J→Submodule K (Q→K)) (hH:∀ j,H j≠⊤)
    (p:MvPolynomial Q K) (hp:p≠0) :
    ∃ eta:Q→K,MvPolynomial.eval eta p≠0∧∀ j,eta∉H j := by
  classical
  obtain ⟨g,hg,hgood⟩:=MMRank.polynomial_open_matrixSubspaceGeneric
    (fun _:Unit=>(1:Matrix Q Q K)) H
  obtain ⟨eta,hη⟩:=MMRank.exists_eval_all_ne_zero (fun _:Unit=>p*g) (fun _=>mul_ne_zero hp hg)
  have he: MvPolynomial.eval eta p*MvPolynomial.eval eta g≠0:=by simpa using hη ()
  have hpη:MvPolynomial.eval eta p≠0:=fun hz=>he (by rw [hz,zero_mul])
  have hgη:MvPolynomial.eval eta g≠0:=fun hz=>he (by rw [hz,mul_zero])
  refine ⟨eta,hpη,?_⟩
  intro j hj
  apply hH j
  apply top_unique
  intro x hx
  have hh:=hgood eta hgη j () (by simpa using hj) x
  simpa using hh

theorem polynomial_open_matrixDirectionGeneric
    (U:I→Matrix P Q K):
    ∃ g:MvPolynomial Q K,g≠0∧∀ eta,MvPolynomial.eval eta g≠0→MMRank.MatrixDirectionGeneric U eta := by
  classical
  let Bad:={ij:I×I // ∃ x:Q→K,∃ a b:P,
    ((U ij.1).mulVec x) a*((U ij.2).mulVec x) b≠
      ((U ij.1).mulVec x) b*((U ij.2).mulVec x) a}
  have hw (ij:Bad):∃x:Q→K,∃a b:P,
    ((U ij.val.1).mulVec x) a*((U ij.val.2).mulVec x) b≠
    ((U ij.val.1).mulVec x) b*((U ij.val.2).mulVec x) a:=by
    obtain ⟨x,a,b,h⟩:=ij.property
    exact ⟨x,a,b,h⟩
  choose x a b hxab using hw
  let f (ij:Bad):MvPolynomial Q K:=
    MMRank.matrixVectorPolynomial (U ij.val.1) (a ij)*MMRank.matrixVectorPolynomial (U ij.val.2) (b ij)-
      MMRank.matrixVectorPolynomial (U ij.val.1) (b ij)*MMRank.matrixVectorPolynomial (U ij.val.2) (a ij)
  have hf(ij:Bad):f ij≠0:=by
    intro hz
    have hh:=congrArg (MvPolynomial.eval (x ij)) hz
    simp only [f,map_sub,map_mul,map_zero,MMRank.matrixVectorPolynomial_eval] at hh
    exact hxab ij (sub_eq_zero.mp hh)
  obtain ⟨g,hg,hgood⟩:=MMRank.polynomial_open_finset f hf
  refine ⟨g,hg,?_⟩
  intro eta hη i j he x' a' b'
  by_contra hn
  let ij:Bad:=⟨(i,j),⟨x',a',b',hn⟩⟩
  have hh:=hgood eta hη ij
  apply hh
  simp only [f,map_sub,map_mul,MMRank.matrixVectorPolynomial_eval]
  exact sub_eq_zero.mpr (he (a ij) (b ij))

theorem MatrixTape.RestrictedExact.exists_generic_mask_polynomial [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (H : J → Submodule K (Q → K)) (hH : ∀ j, H j ≠ ⊤)
    (p:MvPolynomial Q K) (hp:p≠0) :
    ∃ eta : Q → K, MvPolynomial.eval eta p≠0 ∧ (∀ j, eta ∉ H j) ∧
      ∀ u : P → K, u ≠ 0 → ∀ B∈N,
        (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0 := by
  classical
  let Bad := {G : Finset I // ∃ B : Matrix S Q K, B∈N ∧ B ≠ 0 ∧
    ∀ i ∈ G, T.beta B i = 0}
  let witness : Bad → Matrix S Q K := fun G => Classical.choose G.property
  have hw (G : Bad) : witness G∈N ∧ witness G ≠ 0 ∧ ∀ i ∈ G.val, T.beta (witness G) i = 0 :=
    Classical.choose_spec G.property
  let M : Sum Bad J → Submodule K (Q → K) :=
    Sum.elim (fun G => (witness G).mulVecLin.ker) H
  have hM (i : Sum Bad J) : M i ≠ ⊤ := by
    cases i with
    | inl G => exact matrix_mulVec_ker_ne_top (hw G).2.1
    | inr j => exact hH j
  obtain ⟨eta,hpη,heta⟩ := exists_avoid_with_polynomial M hM p hp
  refine ⟨eta,hpη, (fun j => heta (Sum.inr j)), ?_⟩
  intro u hu B hBN hprod
  by_contra hB
  let G : Finset I := Finset.univ.filter (fun i => T.maskLin eta u i ≠ 0)
  have hG : ∃ C : Matrix S Q K, C∈N ∧ C ≠ 0 ∧ ∀ i ∈ G, T.beta C i = 0 := by
    refine ⟨B,hBN,hB,fun i hi => ?_⟩
    have hn := (Finset.mem_filter.mp hi).2
    exact (mul_eq_zero.mp (hprod i)).resolve_left hn
  let bad : Bad := ⟨G,hG⟩
  let C := witness bad
  have hCe : C.mulVec eta ≠ 0 := by
    intro hz
    apply heta (Sum.inl bad)
    exact LinearMap.mem_ker.mpr (by simpa [Matrix.mulVecLin_apply] using hz)
  have hzero : C * outerColumnLin eta u = 0 := by
    rw [← h.1 (outerColumnLin eta u) C (hw bad).1]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hg : i ∈ G
    · have hb0 := (hw bad).2.2 i hg
      simp [C,hb0]
    · have hm0 : T.maskLin eta u i = 0 := by
        by_contra hn
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩)
      change T.alpha (outerColumnLin eta u) i = 0 at hm0
      simp [hm0]
  obtain ⟨s,hs⟩ := M3Pointcap.exists_nonzero_coord hCe
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hu
  have hentry : (C * outerColumnLin eta u) s p = C.mulVec eta s * u p := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, outerColumnLin,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    congr 1
    funext q
    change C s q * (eta q * u p) = C s q * eta q * u p
    ring
  have hh : C.mulVec eta s * u p = 0 := by
    rw [← hentry,hzero]
    rfl
  exact mul_ne_zero hs hp hh

theorem MatrixTape.RestrictedExact.exists_normalized_mask_polynomial [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (hU : ∀ i,T.U i≠0) (H : J→Submodule K (Q→K)) (hH : ∀ j,H j≠⊤)
    (p:MvPolynomial Q K) (hp:p≠0) :
    ∃ eta : Q→K,∃ u₀ : P→K,∃ c : I→K, MvPolynomial.eval eta p≠0∧
      (∀ j,eta∉H j) ∧ (∀ i,(T.U i).mulVec eta≠0) ∧
      (∀ i,c i≠0) ∧ (T.rescaleU c).RestrictedExact N ∧
      (∀ i,(T.rescaleU c).maskLin eta u₀ i=1) ∧
      ∀ u : P→K,u≠0→∀ B∈N,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0 := by
  classical
  let H' : Sum I J→Submodule K (Q→K) := Sum.elim (fun i=>(T.U i).mulVecLin.ker) H
  have hH' (ij : Sum I J) : H' ij≠⊤ := by
    cases ij with
    | inl i=>exact matrix_mulVec_ker_ne_top (hU i)
    | inr j=>exact hH j
  obtain ⟨eta,hpη,heta,hzero⟩:=h.exists_generic_mask_polynomial H' hH' p hp
  have he (i:I) : (T.U i).mulVec eta≠0 := by
    intro hz
    exact heta (Sum.inl i) (LinearMap.mem_ker.mpr hz)
  obtain ⟨u₀,hu₀⟩:=T.exists_full_mask eta he
  let c:=T.maskLin eta u₀
  refine ⟨eta,u₀,c,hpη,fun j=>heta (Sum.inr j),he,hu₀,h.rescaleU c hu₀,?_,?_⟩
  · intro i
    rw [MatrixTape.rescaleU_mask]
    exact inv_mul_cancel₀ (hu₀ i)
  · intro u hu B hB hb
    apply hzero u hu B hB
    intro i
    have hh:=hb i
    rw [MatrixTape.rescaleU_mask,MatrixTape.rescaleU_beta,mul_assoc] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hu₀ i))

#print axioms exists_avoid_with_polynomial
#print axioms polynomial_open_matrixDirectionGeneric
#print axioms MatrixTape.RestrictedExact.exists_normalized_mask_polynomial
end M3Foundation
