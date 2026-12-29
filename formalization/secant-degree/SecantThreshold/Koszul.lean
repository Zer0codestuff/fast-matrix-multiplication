import SecantThreshold.Exterior

noncomputable section
namespace SecantThreshold.Koszul
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {n k : ℕ}

def transfer (n a b : ℕ) := ∑ i : Fin n, create a i ⊗ₖ contract b i

private theorem comm_term (k : ℕ) (i j : Fin n) :
    (create (k+1) i ⊗ₖ contract (k+1) i)ᴴ * (create (k+1) j ⊗ₖ contract (k+1) j) -
    (create k j ⊗ₖ contract (k+2) j) * (create k i ⊗ₖ contract (k+2) i)ᴴ =
      if i = j then
        (1 : Matrix (Blade n (k+1)) _ ℂ) ⊗ₖ (create (k+1) i * contract (k+1) i) -
        (create k i * contract k i) ⊗ₖ (1 : Matrix (Blade n (k+2)) _ ℂ) else 0 := by
  have adj (a) : (contract a i)ᴴ = create a i := conjTranspose_conjTranspose _
  rw [conjTranspose_kronecker,conjTranspose_kronecker,adj,adj,← mul_kronecker_mul,
    ← mul_kronecker_mul]
  have h1 := eq_sub_of_add_eq (car (k := k) i j)
  have h2 := eq_sub_of_add_eq (car (k := k+1) j i)
  change (contract (k+1) i * create (k+1) j) ⊗ₖ (create (k+1) i * contract (k+1) j) -
    (create k j * contract k i) ⊗ₖ (contract (k+2) j * create (k+2) i) = _
  rw [h1,h2]
  by_cases he : i = j
  · subst j
    simp only [ite_true]
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [Matrix.sub_apply,kronecker_apply]
    ring
  · simp only [ite_eq_right he,ite_eq_right (Ne.symm he)]
    ext ⟨x,y⟩ ⟨u,v⟩
    simp

/-- Difference of number operators on bidegree (k+1,k+2). -/
theorem commutator (n k : ℕ) :
    (transfer n (k+1) (k+1))ᴴ * transfer n (k+1) (k+1) -
      transfer n k (k+2) * (transfer n k (k+2))ᴴ = 1 := by
  unfold transfer
  rw [conjTranspose_sum,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum _ _ (∑ _, _)]
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,comm_term]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_sub_distrib]
  ext ⟨s,t⟩ ⟨u,v⟩
  have e1 := congrArg (fun M => M s u) (degree_sum n k)
  have e2 := congrArg (fun M => M t v) (degree_sum n (k+1))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at e1 e2
  rw [← one_kronecker_one]
  simp only [Matrix.sub_apply,Matrix.sum_apply,kronecker_apply,← Finset.mul_sum,
    ← Finset.sum_mul,e1,e2]
  push_cast
  ring

theorem transfer_full (n k : ℕ) :
    (transfer n (k+1) (k+1)).rank = n.choose (k+1) * n.choose (k+2) := by
  have pos := (Matrix.PosDef.one.add_posSemidef
    (posSemidef_self_mul_conjTranspose (transfer n k (k+2))))
  rw [← sub_eq_iff_eq_add.mp (commutator n k)] at pos
  rw [← rank_conjTranspose_mul_self,rank_of_isUnit _ pos.isUnit, Fintype.card_prod,
    blade_card,blade_card]

theorem square_full (a : ℕ) (ha : 1 ≤ a) :
    (transfer (2*a+1) a a).rank = ((2*a+1).choose a)^2 ∧
    Function.Bijective (transfer (2*a+1) a a).mulVec := by
  obtain _|k := a
  · omega
  let L := transfer (2*(k+1)+1) (k+1) (k+1)
  have he : (2*(k+1)+1).choose (k+2) = (2*(k+1)+1).choose (k+1) := by
    conv => lhs; arg 2; rw [show k+2 = 2*(k+1)+1-(k+1) by omega]
    exact Nat.choose_symm (by omega)
  have h := transfer_full (2*(k+1)+1) k
  rw [he,← pow_two] at h
  refine ⟨h,?_⟩
  have sur : Function.Surjective L.mulVec := mulVec_surjective_iff_rank_eq_card.mpr
    (by rw [Fintype.card_prod,blade_card,blade_card,he,← pow_two]; exact h)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.mulVecLin)
    (by simp [Fintype.card_prod,mul_comm])).mpr sur,sur⟩

def wedge (k : ℕ) (x : Fin n → ℂ) := ∑ i, x i • create k i

theorem wedge_square (x : Fin n → ℂ) :
    wedge (k+1) x * wedge k x = 0 := by
  let M := wedge (k+1) x * wedge k x
  have hh : M + M = 0 := by
    unfold M wedge
    simp only [Matrix.sum_mul,Matrix.mul_sum]
    conv => lhs; rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_comm (x j),
      ← smul_add,← smul_add,anti_create,smul_zero,smul_zero]
  ext i j
  have e := congrArg (fun A => A i j) hh
  change M i j + M i j = 0 at e
  change M i j = 0
  linear_combination e / 2

theorem wedge_contraction (x : Fin n → ℂ) (i : Fin n) :
    contract (k+1) i * wedge (k+1) x + wedge k x * contract k i =
    x i • (1 : Matrix (Blade n (k+1)) _ ℂ) := by
  unfold wedge
  rw [Matrix.mul_sum,Matrix.sum_mul,← sum_add_distrib]
  simp_rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,car]
  simp [smul_ite]

theorem contract_rank (k : ℕ) (i : Fin n) : (contract k i).rank ≤ (n-1).choose k := by
  let s := univ.filter (fun t : Blade n k => i ∉ t.val)
  apply (rank_le_card_of_support_subset _ s ?_).trans
  · have hin : s.image Subtype.val ⊆ powersetCard k (univ.erase i) := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
        ⟨fun he => (mem_filter.mp hu).2 (he ▸ hj),mem_univ _⟩,u.property⟩
    simpa [card_image_of_injective _ Subtype.val_injective,card_powersetCard,
      card_erase_of_mem] using card_le_card hin
  · intro t ht
    refine mem_filter.mpr ⟨mem_univ _,fun hi => ht ?_⟩
    funext u
    change contract k i t u = 0
    simp [contract,create,hi]

theorem wedge_rank (k : ℕ) (x : Fin n → ℂ) : (wedge k x).rank ≤ (n-1).choose k := by
  by_cases hx : x = 0
  · simp [wedge,hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : wedge k x * contract k i * wedge k x = x i • wedge k x := by
    have e := congrArg (fun M => M * wedge k x) (wedge_contraction (k := k) x i)
    simp only [Matrix.add_mul,Matrix.mul_assoc, wedge_square,Matrix.mul_zero,zero_add,
      Matrix.smul_mul,Matrix.one_mul] at e
    rw [Matrix.mul_assoc]
    exact e
  rw [← rank_smul_of_mem_nonZeroDivisors (wedge k x)
    (mem_nonZeroDivisors_of_ne_zero (show x i ≠ 0 from hi)), ← h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (contract_rank k i))
end SecantThreshold.Koszul
