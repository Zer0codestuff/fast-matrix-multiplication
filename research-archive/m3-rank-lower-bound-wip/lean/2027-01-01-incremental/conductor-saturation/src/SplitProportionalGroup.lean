import SplitPermutation
/-! Compress any group of split-permutation summands with proportional
literal U factors into one matrix of rank at most the S dimension. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.BrentExact.split_proportional_group_bound
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (U₀ : Matrix P Q K)
    (hprop : ∀ i∈G, ∃ c : K, T.U i = c • U₀)
    (hlow : ∀ i∉G, (T.V i).rank ≤ 1) :
    Fintype.card P * Fintype.card Q * Fintype.card S ≤
      Fintype.card S + Fintype.card I - G.card := by
  classical
  let R : Matrix S (P × Q × S) K := fun s x => if s = x.2.2 then U₀ x.1 x.2.1 else 0
  let c : I → K := fun i => if hi : i ∈ G then (hprop i hi).choose else 0
  let A : I → Matrix (P × Q × S) S K := fun i => T.splitLeft i * T.V i
  have hR (i : I) (hi : i∈G) : T.splitRight i = c i • R := by
    have hu : T.U i = c i • U₀ := by
      simpa only [c,dif_pos hi] using (hprop i hi).choose_spec
    ext s x
    change (if s = x.2.2 then T.U i x.1 x.2.1 else 0) =
      c i * (if s = x.2.2 then U₀ x.1 x.2.1 else 0)
    rw [hu]
    split <;> simp [Matrix.smul_apply,smul_eq_mul]
  have hgroup : (∑ i ∈ G, A i * T.splitRight i) =
      (∑ i ∈ G, c i • A i) * R := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR i hi, Matrix.mul_smul,Matrix.smul_mul]
  let C : Matrix (P × Q × S) (P × Q × S) K := ∑ i∈G, A i * T.splitRight i
  have hC : C.rank ≤ Fintype.card S := by
    change (∑ i∈G, A i * T.splitRight i).rank ≤ _
    rw [hgroup]
    exact (Matrix.rank_mul_le_right _ _).trans R.rank_le_card_height
  let F : Option I → Matrix (P × Q × S) (P × Q × S) K :=
    fun k => k.elim C (fun i => if i∈G then 0 else A i * T.splitRight i)
  have hfilter : (Finset.univ.filter fun i : I => i∉G) = Gᶜ := by
    ext i
    simp
  have hf : ∑ i, F i = 1 := by
    rw [Fintype.sum_option]
    change C + ∑ i, (if i∈G then (0 : Matrix (P × Q × S) (P × Q × S) K)
          else A i * T.splitRight i) = 1
    have he : ∑ i, (if i∈G then (0 : Matrix (P × Q × S) (P × Q × S) K)
          else A i * T.splitRight i) = ∑ i∈Gᶜ, A i * T.splitRight i := by
      rw [← hfilter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hg : i∈G <;> simp [hg]
    rw [he]
    change (∑ i∈G, A i * T.splitRight i) + ∑ i∈Gᶜ, A i * T.splitRight i = 1
    rw [Finset.sum_add_sum_compl]
    exact h.split_sum_eq_one
  have hr := MMRank.matrix_rank_sum_le F
  rw [hf,Matrix.rank_one,Fintype.card_prod,Fintype.card_prod,← mul_assoc,Fintype.sum_option] at hr
  have hle : (∑ i : I, (F (some i)).rank) ≤ Fintype.card I - G.card := by
    calc
      ∑ i : I, (F (some i)).rank ≤ ∑ i : I, (if i∈G then 0 else 1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hg : i∈G
        · simp [F,hg]
        · simp only [F,Option.elim_some,hg,if_false]
          exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hlow i hg)
      _ = _ := by
        rw [← Finset.card_compl, Finset.card_eq_sum_ones, ← hfilter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hg : i∈G <;> simp [hg]
  have hcn : (F none).rank ≤ Fintype.card S := hC
  have hG := Finset.card_le_univ G
  omega

#print axioms MatrixTape.BrentExact.split_proportional_group_bound
end M3Foundation
