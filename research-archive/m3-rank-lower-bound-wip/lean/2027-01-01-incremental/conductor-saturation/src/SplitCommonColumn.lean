import SplitPermutation
import IdentityResidualRanges
/-! A three-label common-column high-rank group forces every other W
coefficient into the annihilator plane by residual range saturation. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable def splitContract [DecidableEq Q] [DecidableEq S] (a : P → K) :
    Matrix (Q × S) (P × Q × S) K :=
  fun r x => if r = x.2 then a x.1 else 0

noncomputable def splitRightFactor [DecidableEq S] (b : Q → K) :
    Matrix S (Q × S) K :=
  fun s r => if s = r.2 then b r.1 else 0

theorem MatrixTape.splitRight_commonColumn [DecidableEq Q] [DecidableEq S]
    (T : MatrixTape K P Q S I) (i : I) (a : P → K) (b : Q → K)
    (hu : T.U i = Matrix.vecMulVec a b) :
    T.splitRight i = splitRightFactor b * splitContract (S := S) a := by
  ext s x
  rw [Matrix.mul_apply]
  simp [MatrixTape.splitRight,splitRightFactor,splitContract,hu,Matrix.vecMulVec_apply,
    mul_ite,ite_mul,mul_comm]

theorem MatrixTape.splitContraction_entry [DecidableEq Q] [DecidableEq S]
    (T : MatrixTape K P Q S I) (i : I) (a : P → K) (r : Q × S) (x : P × Q × S) :
    (splitContract (Q := Q) (S := S) a * (T.splitLeft i * T.V i * T.splitRight i)) r x =
      T.U i x.1 x.2.1 * T.V i r.1 x.2.2 * (T.W i).mulVec a r.2 := by
  rw [Matrix.mul_apply]
  simp_rw [T.split_apply]
  calc
    _ = ∑ p : P, a p * (T.U i x.1 x.2.1 * T.V i r.1 x.2.2 * T.W i r.2 p) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p hp
      simp [splitContract,ite_mul]
    _ = _ := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

theorem MatrixTape.BrentExact.common_column_three_W_plane
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3)
    (hS : Fintype.card S = 3) (hI : Fintype.card I = 21)
    (G : Finset I) (hG : G.card = 3) (a : P → K)
    (hcommon : ∀ i∈G, ∃ b : Q → K, T.U i = Matrix.vecMulVec a b)
    (hlow : ∀ i∉G, (T.V i).rank ≤ 1)
    (hU : ∀ i∉G, T.U i ≠ 0) (hV : ∀ i∉G, T.V i ≠ 0) :
    ∀ i∉G, (T.W i).mulVec a = 0 := by
  classical
  let M : I → Matrix (P × Q × S) (P × Q × S) K :=
    fun i => T.splitLeft i * T.V i * T.splitRight i
  let R : Matrix (Q × S) (P × Q × S) K := splitContract a
  let f := fun i => (M i).mulVecLin
  have hs : ∑ i, f i = LinearMap.id := by
    change ∑ i, (M i).mulVecLin = LinearMap.id
    have hh : (∑ i, M i).mulVecLin = ∑ i, (M i).mulVecLin := by
      ext x j
      simp
    rw [← hh]
    have hs' : ∑ i, M i = 1 := h.split_sum_eq_one
    rw [hs']
    simp
  have hr : R.rank ≤ 9 := by
    have hr' := R.rank_le_card_height
    rwa [Fintype.card_prod,hQ,hS] at hr'
  have hdim := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,hP,hQ,hS] at hdim
  have hHdim : 18 ≤ Module.finrank K R.mulVecLin.ker := by omega
  have hkill : ∀ i∈G, R.mulVecLin.ker ≤ (f i).ker := by
    intro i hi x hx
    obtain ⟨b,hb⟩ := hcommon i hi
    have hsR := T.splitRight_commonColumn i a b hb
    change R.mulVec x = 0 at hx
    change ((T.splitLeft i * T.V i * T.splitRight i).mulVec x) = 0
    rw [hsR, ← Matrix.mulVec_mulVec x (T.splitLeft i * T.V i)
      (splitRightFactor b * splitContract (S := S) a),
      ← Matrix.mulVec_mulVec x (splitRightFactor b) (splitContract (S := S) a)]
    change (T.splitLeft i * T.V i).mulVec ((splitRightFactor b).mulVec (R.mulVec x)) = 0
    rw [hx,Matrix.mulVec_zero,Matrix.mulVec_zero]
  have hbudget : (∑ i, if i∈G then 0 else Module.finrank K (f i).range) ≤
      Module.finrank K R.mulVecLin.ker := by
    have hle : (∑ i, if i∈G then 0 else Module.finrank K (f i).range) ≤
        ∑ i : I, (if i∈G then 0 else 1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hg : i∈G
      · simp [hg]
      · simp only [hg,ite_false]
        change Module.finrank K (M i).mulVecLin.range ≤ 1
        rw [Matrix.finrank_range_mulVecLin]
        exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hlow i hg)
    have hfilter : (Finset.univ.filter fun i : I => i∉G) = Gᶜ := by
      ext i
      simp
    have hcount : (∑ i : I, (if i∈G then 0 else 1 : ℕ)) = 18 := by
      have hc : Gᶜ.card = 18 := by rw [Finset.card_compl,hI,hG]
      rw [← hc,Finset.card_eq_sum_ones,← hfilter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hg : i∈G <;> simp [hg]
    rw [hcount] at hle
    exact hle.trans hHdim
  have hres := identity_residual_ranges f hs G R.mulVecLin.ker hkill hbudget
  intro i hi
  have hR : R * M i = 0 := by
    ext r x
    have hx := hres i hi ⟨Pi.single x 1,rfl⟩
    change R.mulVec ((M i).mulVec (Pi.single x 1)) = 0 at hx
    rw [Matrix.mulVec_mulVec] at hx
    have hh := congrFun hx r
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using hh
  have hu : ∃ p q, T.U i p q ≠ 0 := by
    by_contra! hn
    exact hU i hi (Matrix.ext hn)
  have hv : ∃ q s, T.V i q s ≠ 0 := by
    by_contra! hn
    exact hV i hi (Matrix.ext hn)
  obtain ⟨p,q,hpq⟩ := hu
  obtain ⟨q',s,hqs⟩ := hv
  funext s'
  have hh := congrArg (fun X : Matrix (Q × S) (P × Q × S) K => X (q',s') (p,q,s)) hR
  change (splitContract (Q := Q) (S := S) a * (T.splitLeft i * T.V i * T.splitRight i)) (q',s') (p,q,s) = 0 at hh
  rw [T.splitContraction_entry] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hpq hqs)

#print axioms MatrixTape.BrentExact.common_column_three_W_plane
end M3Foundation
