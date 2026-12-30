import RegularPencilGeneric
import PencilRankOneReduction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! A native regular test space on at most eleven labels has commuting
semisimple normalized tests. An arbitrary invertible test in that space
can serve as normalization even if some of its literal coefficients
vanish. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [DecidableEq P] [Fintype Q] [Fintype I]

def RelativeNoDefect (A:Matrix P P K) : Prop :=
  ∀ c:K,(A.mulVecLin-c • 1).ker⊓(A.mulVecLin-c • 1).range=(⊥ : Submodule K (P→K))

theorem native_regular_generically_commuting
    {T:MatrixTape K P Q P I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix P P K)) (hE:supported T G E)
    (hG:G.card≤11) (hreg:∃ A:E,A.val.det≠0) :
    ∃ A:E,A.val.det≠0 ∧
      (∀ C∈E,RelativeNoDefect (A.val⁻¹*C)) ∧
      (∀ C∈E,∀ D∈E,Commute (A.val⁻¹*C) (A.val⁻¹*D)) := by
  classical
  let G' := supportUnion T G E
  have hG' := supportUnion_supported G E hE
  have hcard : G'.card≤11 := (Finset.card_le_card (supportUnion_subset T G E)).trans hG
  obtain ⟨A,hA,hγ⟩:=regular_generic_coeff_nonzero T G' E (supportUnion_form_nonzero T G E) hreg
  let L:=(A.val⁻¹).mulVecLin
  have hLA:L.comp A.val.mulVecLin=LinearMap.id := by
    change (A.val⁻¹).mulVecLin.comp A.val.mulVecLin=LinearMap.id
    rw [← Matrix.mulVecLin_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.mulVecLin_one]
  have hC (C:Matrix P P K) (hC:C∈E) : RelativeNoDefect (A.val⁻¹*C) := by
    intro c
    have hh:=native_regular_pencil_defect_zero h hq hp G' hcard A.val C
      (fun i hi=>hG' A.val A.property i hi) (fun i hi=>hG' C hC i hi)
      (fun i hi=>hγ i hi) L hLA c
    rw [Matrix.mulVecLin_mul]
    exact hh
  refine ⟨A,hA,hC,?_⟩
  intro C hc D hd
  let M:=(A.val⁻¹*C).mulVecLin
  let N:=(A.val⁻¹*D).mulVecLin
  have hcomm : Commute M N := by
    apply rankOneComm_pencil_commute M N (hC C hc)
    · intro c d
      have hh:=hC (D+c • C) (E.add_mem hd (E.smul_mem c hc)) d
      rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mulVecLin_add,matrix_mulVecLin_smul] at hh
      exact hh
    · have hh:=native_regular_pencil_comm_rank_le_one h hq hp G' hcard A.val C D
        (fun i hi=>hG' A.val A.property i hi) (fun i hi=>hG' C hc i hi)
        (fun i hi=>hG' D hd i hi) (fun i hi=>hγ i hi) L hLA
      change Module.finrank K (M.comp N-N.comp M).range≤1
      have hm : M=L.comp C.mulVecLin:=Matrix.mulVecLin_mul A.val⁻¹ C
      have hn : N=L.comp D.mulVecLin:=Matrix.mulVecLin_mul A.val⁻¹ D
      rw [hm,hn]
      exact hh
  change (A.val⁻¹*C)*(A.val⁻¹*D)=(A.val⁻¹*D)*(A.val⁻¹*C)
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul (A.val⁻¹*C) (A.val⁻¹*D),Matrix.mulVecLin_mul (A.val⁻¹*D) (A.val⁻¹*C)]
  exact hcomm.eq

theorem matrix_inverse_commute_of_two_sided (X Y Z:Matrix P P K)
    (hx:X*Y=1) (hy:Y*X=1) (h:Commute X Z) : Commute Y Z := by
  change Y*Z=Z*Y
  calc
    Y*Z=Y*(Z*(X*Y)) := by rw [hx,Matrix.mul_one]
    _=Y*((Z*X)*Y) := by rw [Matrix.mul_assoc]
    _=Y*((X*Z)*Y) := by rw [h.eq]
    _=(Y*X)*Z*Y := by simp [Matrix.mul_assoc]
    _=Z*Y := by rw [hy,Matrix.one_mul]

theorem relative_change_base (A B C:Matrix P P K)
    (hA:A.det≠0) (hB:B.det≠0) :
    B⁻¹*C=(B⁻¹*A)*(A⁻¹*C) := by
  symm
  calc
    (B⁻¹*A)*(A⁻¹*C)=B⁻¹*(A*A⁻¹)*C:=by simp [Matrix.mul_assoc]
    _=B⁻¹*C:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.mul_one]

theorem relative_change_base_commute (A B C D:Matrix P P K)
    (hA:A.det≠0) (hB:B.det≠0)
    (hBC:Commute (A⁻¹*B) (A⁻¹*C))
    (hBD:Commute (A⁻¹*B) (A⁻¹*D))
    (hCD:Commute (A⁻¹*C) (A⁻¹*D)) :
    Commute (B⁻¹*C) (B⁻¹*D) := by
  have hX : (A⁻¹*B)*(B⁻¹*A)=1 := by
    calc
      _=A⁻¹*(B*B⁻¹)*A:=by simp [Matrix.mul_assoc]
      _=1:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  have hY : (B⁻¹*A)*(A⁻¹*B)=1 := by
    calc
      _=B⁻¹*(A*A⁻¹)*B:=by simp [Matrix.mul_assoc]
      _=1:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.mul_one,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]
  rw [relative_change_base A B C hA hB,relative_change_base A B D hA hB]
  have hYC:=matrix_inverse_commute_of_two_sided _ _ _ hX hY hBC
  have hYD:=matrix_inverse_commute_of_two_sided _ _ _ hX hY hBD
  change ((B⁻¹*A)*(A⁻¹*C))*((B⁻¹*A)*(A⁻¹*D))=
    ((B⁻¹*A)*(A⁻¹*D))*((B⁻¹*A)*(A⁻¹*C))
  calc
    _=(B⁻¹*A)*((A⁻¹*C)*(B⁻¹*A))*(A⁻¹*D):=by simp [Matrix.mul_assoc]
    _=(B⁻¹*A)*((B⁻¹*A)*(A⁻¹*C))*(A⁻¹*D):=by rw [hYC.eq]
    _=((B⁻¹*A)*(B⁻¹*A))*((A⁻¹*C)*(A⁻¹*D)):=by simp [Matrix.mul_assoc]
    _=((B⁻¹*A)*(B⁻¹*A))*((A⁻¹*D)*(A⁻¹*C)):=by rw [hCD.eq]
    _=(B⁻¹*A)*((B⁻¹*A)*(A⁻¹*D))*(A⁻¹*C):=by simp [Matrix.mul_assoc]
    _=(B⁻¹*A)*((A⁻¹*D)*(B⁻¹*A))*(A⁻¹*C):=by rw [hYD.eq]
    _=_:=by simp [Matrix.mul_assoc]

theorem relative_change_base_no_defect (A B C:Matrix P P K)
    (hA:A.det≠0) (hB:B.det≠0)
    (hBC:Commute (A⁻¹*B) (A⁻¹*C))
    (hB0:RelativeNoDefect (A⁻¹*B)) (hC0:RelativeNoDefect (A⁻¹*C)) :
    RelativeNoDefect (B⁻¹*C) := by
  classical
  let X:=(A⁻¹*B).mulVecLin
  let Y:=(A⁻¹*C).mulVecLin
  let Z:=(B⁻¹*A).mulVecLin
  have hXY:Commute X Y:=by
    change X.comp Y=Y.comp X
    change (A⁻¹*B).mulVecLin.comp (A⁻¹*C).mulVecLin=(A⁻¹*C).mulVecLin.comp (A⁻¹*B).mulVecLin
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,hBC.eq]
  have hZX:Z.comp X=LinearMap.id := by
    change (B⁻¹*A).mulVecLin.comp (A⁻¹*B).mulVecLin=LinearMap.id
    rw [← Matrix.mulVecLin_mul]
    have he : (B⁻¹*A)*(A⁻¹*B)=1 := by
      calc
        _=B⁻¹*(A*A⁻¹)*B:=by simp [Matrix.mul_assoc]
        _=1:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.mul_one,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]
    rw [he,Matrix.mulVecLin_one]
  obtain ⟨b,la,mu,hla,hmu⟩:=simultaneous_pair_eigenbasis_of_no_defect X Y hXY hB0 hC0
  have hla0 (i:Fin (Module.finrank K (P→K))) : la i≠0 := by
    intro he
    have hh:=LinearMap.congr_fun hZX (b i)
    change Z (X (b i))=b i at hh
    rw [hla,he,zero_smul,map_zero] at hh
    exact b.ne_zero i hh.symm
  let L : Module.End K (P→K):=(B⁻¹*C).mulVecLin
  have hL:L=Z.comp Y := by
    change (B⁻¹*C).mulVecLin=(B⁻¹*A).mulVecLin.comp (A⁻¹*C).mulVecLin
    rw [relative_change_base A B C hA hB,Matrix.mulVecLin_mul]
  have hEig (i:Fin (Module.finrank K (P→K))) : L (b i)=(mu i/la i) • b i := by
    have hh:=LinearMap.congr_fun hZX (b i)
    change Z (X (b i))=b i at hh
    rw [hla,map_smul] at hh
    have hz : Z (b i)=(la i)⁻¹ • b i := by
      calc
        Z (b i)=(la i)⁻¹ • (la i • Z (b i)):=by rw [smul_smul,inv_mul_cancel₀ (hla0 i),one_smul]
        _=(la i)⁻¹ • b i:=by rw [hh]
    rw [hL,LinearMap.comp_apply,hmu,map_smul,hz,smul_smul,div_eq_mul_inv]
  have hspan : (⨆ c:K,L.eigenspace c)=⊤ := by
    apply eq_top_iff.mpr
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_iSup_of_mem (mu i/la i) (Module.End.mem_eigenspace_iff.mpr (hEig i))
  exact no_defect_of_eigenspace_span L hspan

/-- All invertible normalizations of a regular native test space on
at most eleven labels are semisimple and pairwise commuting. -/
theorem native_regular_relative_commuting
    {T:MatrixTape K P Q P I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix P P K)) (hE:supported T G E)
    (hG:G.card≤11) (B:Matrix P P K) (hBE:B∈E) (hB:B.det≠0) :
    (∀ C∈E,RelativeNoDefect (B⁻¹*C)) ∧
      (∀ C∈E,∀ D∈E,Commute (B⁻¹*C) (B⁻¹*D)) := by
  obtain ⟨A,hA,hn,hc⟩:=native_regular_generically_commuting h hp hq G E hE hG ⟨⟨B,hBE⟩,hB⟩
  refine ⟨?_,?_⟩
  · intro C hC
    exact relative_change_base_no_defect A.val B C hA hB (hc B hBE C hC) (hn B hBE) (hn C hC)
  · intro C hC D hD
    exact relative_change_base_commute A.val B C D hA hB (hc B hBE C hC) (hc B hBE D hD) (hc C hC D hD)

#print axioms native_regular_relative_commuting
end M3Native
