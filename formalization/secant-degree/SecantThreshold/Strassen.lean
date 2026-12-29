import SecantThreshold.Direction

noncomputable section
namespace SecantThreshold
open Matrix SecantDegree MvPolynomial Finset

def three (d : ℕ) : Fin 3 → ℕ := ![3,d,d]
variable {d : ℕ}
def entry (a : Fin 3) (i j : Fin d) : BasisIdx (three d) :=
  Fin.cases a (Fin.cases i (Fin.cases j (fun x => Fin.elim0 x)))

@[simp] private theorem entry0 (a : Fin 3) (i j : Fin d) : entry a i j 0 = a := rfl
@[simp] private theorem entry1 (a : Fin 3) (i j : Fin d) : entry a i j 1 = i := rfl
@[simp] private theorem entry2 (a : Fin 3) (i j : Fin d) : entry a i j 2 = j := rfl

def skew3 {R : Type} [Zero R] [Neg R] (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,z,-y; -z,0,x; y,-x,0]

def strassen {R : Type} [Zero R] [Neg R] (T : BasisIdx (three d) → R) :
    Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) R := Matrix.of fun r s =>
  skew3 (T (entry 0 r.2 s.2)) (T (entry 1 r.2 s.2)) (T (entry 2 r.2 s.2)) r.1 s.1

def G (d : ℕ) : Poly (three d) := (strassen (d := d) X).det

theorem G_homogeneous (d : ℕ) : (G d).IsHomogeneous (3*d) := by
  rw [show 3*d = Fintype.card (Fin 3 × Fin d) by simp]
  apply det_homogeneous
  rintro ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;> simp [strassen,skew3,Matrix.cons_val]
    <;> first | exact isHomogeneous_zero _ _ _ | exact isHomogeneous_X _ _ |
      exact (isHomogeneous_X ℂ _).neg

theorem eval_G (T : Tensor (three d)) :
    eval T (G d) = (strassen T).det := by
  rw [G,RingHom.map_det]
  congr 1
  ext ⟨i,u⟩ ⟨j,v⟩
  change eval T (strassen (d := d) X (i,u) (j,v)) = _
  fin_cases i <;> fin_cases j <;> simp [strassen,skew3,Matrix.cons_val]

theorem strassen_line (T U : Tensor (three d)) (z : ℂ) :
    strassen (T + z • U) = strassen T + z • strassen U := by
  ext ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;> simp [strassen,skew3,Matrix.cons_val,add_comm]

theorem strassen_pure (v : Factors (three d)) :
    (strassen (rankOne v)).rank ≤ 2 := by
  let A : Matrix (Fin 3 × Fin d) (Fin 3) ℂ :=
    Matrix.of fun r j => if r.1 = j then v 1 r.2 else 0
  let B : Matrix (Fin 3) (Fin 3 × Fin d) ℂ :=
    Matrix.of fun i s => if i = s.1 then v 2 s.2 else 0
  let C := skew3 (v 0 (0 : Fin 3)) (v 0 (1 : Fin 3)) (v 0 (2 : Fin 3))
  have he : strassen (rankOne v) = A*C*B := by
    ext ⟨i,u⟩ ⟨j,w⟩
    simp [A,B, Matrix.mul_apply,ite_mul,mul_ite]
    fin_cases i <;> fin_cases j <;>
      simp [strassen,C,skew3,Matrix.cons_val,rankOne,Fin.prod_univ_three] <;>
      exact Or.inl (by ring)
  have hr : C.rank ≤ 2 := by
    have le := C.rank_le_card_width
    rw [Fintype.card_fin] at le
    by_contra! h
    have eq : C.rank = Fintype.card (Fin 3) := by rw [Fintype.card_fin];omega
    have unit := (C.isUnit_iff_isUnit_det).mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr eq))
    apply (isUnit_iff_ne_zero.mp unit)
    simp [C,skew3,Matrix.det_fin_three]
    ring
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)

theorem G_budget (d : ℕ) : Budget 2 (G d) := by
  intro T v
  obtain ⟨g,hg,e⟩ := det_budget (strassen T) _ (strassen_pure v)
  exact ⟨g,hg,fun z => by rw [eval_G,strassen_line,e]⟩

def cyclicTensor (σ : Equiv.Perm (Fin d)) : Tensor (three d) := fun c =>
  let i : Fin d := c 1
  let j : Fin d := c 2
  if (show Fin 3 from c 0) = (0 : Fin 3) then if i = j then 1 else 0
  else if (show Fin 3 from c 0) = (1 : Fin 3) then if i = j then (i.val : ℂ) else 0
  else if σ i = j then 1 else 0

@[simp] private theorem cyclicTensor0 (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    cyclicTensor σ (entry 0 i j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [cyclicTensor, h]

@[simp] private theorem cyclicTensor1 (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    cyclicTensor σ (entry 1 i j) = if i = j then (i.val : ℂ) else 0 := by
  by_cases h : i = j <;> simp [cyclicTensor, h]

@[simp] private theorem cyclicTensor2 (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    cyclicTensor σ (entry 2 i j) = if σ i = j then 1 else 0 := by
  by_cases h : σ i = j <;> simp [cyclicTensor, h]

private theorem sum_ite_mul (a : Fin d) (c : ℂ) (f : Fin d → ℂ) :
    (∑ j : Fin d, (if a = j then c else 0) * f j) = c * f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hne; simp [hne.symm]
  · intro h; exact (h (mem_univ a)).elim

/-- For X=I, diagonal Y and a fixed-point-free shift Z the commutator is an
invertible weighted permutation matrix. -/
theorem strassen_invertible (σ : Equiv.Perm (Fin d)) (hs : ∀ i, σ i ≠ i) :
    IsUnit (strassen (cyclicTensor σ)) := by
  apply mulVec_injective_iff_isUnit.mp
  suffices ker : ∀ x, strassen (cyclicTensor σ) *ᵥ x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (ker (x-y) (by rw [mulVec_sub,he,sub_self]))
  intro x hx
  have e0 (i : Fin d) : x (1,σ i) - (i.val : ℂ)*x (2,i) = 0 := by
    have h := congrFun hx (0,i)
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,strassen,
      Matrix.of_apply,skew3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,cyclicTensor0,cyclicTensor1,cyclicTensor2,
      Pi.zero_apply,zero_mul,sum_const_zero,zero_add,neg_mul,sum_neg_distrib,
      sum_ite_mul,one_mul] at h
    linear_combination h
  have e1 (i : Fin d) : -x (0,σ i) + x (2,i) = 0 := by
    have h := congrFun hx (1,i)
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,strassen,
      Matrix.of_apply,skew3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,cyclicTensor0,cyclicTensor1,cyclicTensor2,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero,neg_mul,sum_neg_distrib,
      sum_ite_mul,one_mul] at h
    linear_combination h
  have e2 (i : Fin d) : (i.val : ℂ)*x (0,i) - x (1,i) = 0 := by
    have h := congrFun hx (2,i)
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,strassen,
      Matrix.of_apply,skew3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,cyclicTensor0,cyclicTensor1,cyclicTensor2,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero,neg_mul,sum_neg_distrib,
      sum_ite_mul,one_mul] at h
    linear_combination h
  have h0 (j : Fin d) : x (0,j) = 0 := by
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hne : ((σ i).val : ℂ) - i.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show (σ i).val ≠ i.val from fun he => hs i (Fin.ext he)))
    apply (mul_eq_zero.mp (show (((σ i).val : ℂ) - i.val) * x (0,σ i) = 0 from
      by linear_combination e0 i + e2 (σ i) + (i.val : ℂ) * e1 i)).resolve_left hne
  funext ⟨a,i⟩
  fin_cases a
  · exact h0 i
  · simpa [h0] using e2 i
  · simpa [h0] using e1 i

theorem G_ne_zero (hd : 2 ≤ d) : G d ≠ 0 := by
  let : NeZero d := ⟨by omega⟩
  let σ := Equiv.addRight (⟨1,hd⟩ : Fin d)
  have hs : ∀ i, σ i ≠ i := by
    intro i he
    have h := add_left_cancel (show i + (⟨1,hd⟩ : Fin d) = i + 0 from he.trans (add_zero _).symm)
    exact absurd (congrArg Fin.val h) (by simp)
  have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (strassen_invertible σ hs))
  rw [← eval_G] at hn
  exact fun h => hn (by rw [h,map_zero])
end SecantThreshold
