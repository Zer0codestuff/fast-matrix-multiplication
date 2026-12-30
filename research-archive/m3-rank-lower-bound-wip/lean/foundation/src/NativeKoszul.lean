import PhysicalChart
/-! Width-m native Koszul lower bound on a symmetric 2-by-2 test triple,
including characteristic two. -/
open scoped BigOperators
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

abbrev Triple (X : Type*) := X × X × X

def skew3 (x y z : K) : Triple K →ₗ[K] Triple K where
  toFun v := (-z*v.2.1+y*v.2.2,z*v.1-x*v.2.2,-y*v.1+x*v.2.1)
  map_add' a b := by
    apply Prod.ext
    · change -z*(a.2.1+b.2.1)+y*(a.2.2+b.2.2)=_ ; simp only [Prod.fst_add]; ring
    · apply Prod.ext <;> simp <;> ring
  map_smul' t a := by
    apply Prod.ext
    · change -z*(t*a.2.1)+y*(t*a.2.2)=t*(-z*a.2.1+y*a.2.2); ring
    · apply Prod.ext <;> simp [smul_eq_mul] <;> ring

theorem skew3_rank_le (x y z : K) : Module.finrank K (skew3 x y z).range ≤ 2 := by
  by_cases h : (x,y,z) = (0,0,0)
  · have hx := congrArg Prod.fst h
    have hy := congrArg (fun a : Triple K => a.2.1) h
    have hz := congrArg (fun a : Triple K => a.2.2) h
    change x=0 at hx
    change y=0 at hy
    change z=0 at hz
    subst x; subst y; subst z
    have he : skew3 (0 : K) 0 0 = 0 := by
      apply LinearMap.ext
      intro a
      simp [skew3]
    rw [he,LinearMap.range_zero,finrank_bot]
    omega
  · have hker : (skew3 x y z).ker ≠ ⊥ := by
      intro he
      have hm : (x,y,z) ∈ (skew3 x y z).ker := by
        apply LinearMap.mem_ker.mpr
        change (-z*y+y*z,z*x-x*z,-y*x+x*y) = (0,0,0)
        apply Prod.ext
        · ring
        · apply Prod.ext <;> ring
      rw [he,Submodule.mem_bot] at hm
      exact h hm
    have hk : 0 < Module.finrank K (skew3 x y z).ker := by
      by_contra hn
      exact hker (Submodule.finrank_eq_zero.mp (by omega))
    have hr := LinearMap.finrank_range_add_finrank_ker (skew3 x y z)
    have hd : Module.finrank K (Triple K) = 3 := by simp [Triple,Module.finrank_prod,Module.finrank_self]
    rw [hd] at hr
    omega

section RankComposition
variable {X Y Z : Type*}
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
  [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem rank_comp_le_left (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) :
    Module.finrank K (g.comp f).range ≤ Module.finrank K g.range := by
  apply Submodule.finrank_mono
  rintro z ⟨x,rfl⟩
  exact ⟨f x,rfl⟩

theorem rank_comp_le_right (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) :
    Module.finrank K (g.comp f).range ≤ Module.finrank K f.range := by
  have hr : (g.comp f).range = (g.domRestrict f.range).range := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨⟨f x,⟨x,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨y,x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩
  rw [hr]
  have he := LinearMap.finrank_range_add_finrank_ker (g.domRestrict f.range)
  omega

theorem rank_sum_le {J : Type*} (G : Finset J) (F : J → X →ₗ[K] Z) :
    Module.finrank K (∑ i ∈ G,F i).range ≤
      ∑ i ∈ G, Module.finrank K (F i).range := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,LinearMap.range_zero,finrank_bot]
  | insert i G hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    apply le_trans (Submodule.finrank_mono (show (F i + ∑ j ∈ G,F j).range ≤
        (F i).range ⊔ (∑ j ∈ G,F j).range by
      rintro z ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨F i x,⟨x,rfl⟩,(∑ j ∈ G,F j) x,⟨x,rfl⟩,rfl⟩))
    have hh := Submodule.finrank_add_le_finrank_add_finrank (F i).range (∑ j ∈ G,F j).range
    exact le_trans hh (Nat.add_le_add_left ih _)

end RankComposition

def tripleBeta (T : MatrixTape K P Q S I) (i : I) :
    Triple (Matrix S Q K) →ₗ[K] Triple K where
  toFun B := (T.beta B.1 i,T.beta B.2.1 i,T.beta B.2.2 i)
  map_add' B C := by
    apply Prod.ext
    · exact congrFun (T.betaLin.map_add B.1 C.1) i
    · apply Prod.ext
      · exact congrFun (T.betaLin.map_add B.2.1 C.2.1) i
      · exact congrFun (T.betaLin.map_add B.2.2 C.2.2) i
  map_smul' a B := by
    apply Prod.ext
    · exact congrFun (T.betaLin.map_smul a B.1) i
    · apply Prod.ext
      · exact congrFun (T.betaLin.map_smul a B.2.1) i
      · exact congrFun (T.betaLin.map_smul a B.2.2) i

def tripleU (U : Matrix P Q K) : Triple K →ₗ[K] Triple (Matrix P Q K) where
  toFun a := (a.1 • U,a.2.1 • U,a.2.2 • U)
  map_add' a b := by apply Prod.ext; exact add_smul _ _ _; apply Prod.ext <;> exact add_smul _ _ _
  map_smul' t a := by apply Prod.ext; exact (smul_smul _ _ _).symm; apply Prod.ext <;> exact (smul_smul _ _ _).symm

def koszulTerm (T : MatrixTape K P Q S I) (C1 C2 C3 : Matrix P S K) (i : I) :
    Triple (Matrix S Q K) →ₗ[K] Triple (Matrix P Q K) :=
  (tripleU (T.U i)).comp ((skew3 (T.gamma C1 i) (T.gamma C2 i) (T.gamma C3 i)).comp
    (tripleBeta T i))

theorem koszulTerm_rank (T : MatrixTape K P Q S I) (C1 C2 C3 : Matrix P S K) (i : I) :
    Module.finrank K (koszulTerm T C1 C2 C3 i).range ≤ 2 := by
  exact le_trans (rank_comp_le_right _ _) (le_trans (rank_comp_le_left _ _) (skew3_rank_le _ _ _))

def nativeKoszul (C1 C2 C3 : Matrix P S K) :
    Triple (Matrix S Q K) →ₗ[K] Triple (Matrix P Q K) where
  toFun B := (-C3*B.2.1+C2*B.2.2,C3*B.1-C1*B.2.2,-C2*B.1+C1*B.2.1)
  map_add' A B := by
    apply Prod.ext
    · change -C3*(A.2.1+B.2.1)+C2*(A.2.2+B.2.2)=_
      simp only [Matrix.mul_add,Prod.fst_add]; abel
    · apply Prod.ext <;> simp [Matrix.mul_add] <;> abel
  map_smul' a B := by
    apply Prod.ext
    · change -C3*(a • B.2.1)+C2*(a • B.2.2)=a • (-C3*B.2.1+C2*B.2.2)
      simp [Matrix.mul_smul,smul_add]
    · apply Prod.ext <;> simp [Matrix.mul_smul,smul_add,smul_sub]

theorem nativeKoszul_sum {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C1 C2 C3 : Matrix P S K) :
    (∑ i, koszulTerm T C1 C2 C3 i) = nativeKoszul (Q := Q) C1 C2 C3 := by
  apply LinearMap.ext
  intro B
  simp only [LinearMap.sum_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ i, (-T.gamma C3 i*T.beta B.2.1 i+T.gamma C2 i*T.beta B.2.2 i) • T.U i) =
      -C3*B.2.1+C2*B.2.2
    simp_rw [add_smul,neg_mul,neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      mul_comm (T.gamma C3 _),mul_comm (T.gamma C2 _)]
    rw [h.mul_cycleCB,h.mul_cycleCB,Matrix.neg_mul]
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ i, (T.gamma C3 i*T.beta B.1 i-T.gamma C1 i*T.beta B.2.2 i) • T.U i) =
        C3*B.1-C1*B.2.2
      simp_rw [sub_smul,Finset.sum_sub_distrib,mul_comm (T.gamma C3 _),mul_comm (T.gamma C1 _)]
      rw [h.mul_cycleCB,h.mul_cycleCB]
    · rw [Prod.snd_sum]
      change (∑ i, (-T.gamma C2 i*T.beta B.1 i+T.gamma C1 i*T.beta B.2.1 i) • T.U i) =
        -C2*B.1+C1*B.2.1
      simp_rw [add_smul,neg_mul,neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
        mul_comm (T.gamma C2 _),mul_comm (T.gamma C1 _)]
      rw [h.mul_cycleCB,h.mul_cycleCB,Matrix.neg_mul]

theorem nativeKoszul_rank_upper {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (C1 C2 C3 : Matrix P S K)
    (hz : ∀ i ∉ G, T.gamma C1 i=0 ∧ T.gamma C2 i=0 ∧ T.gamma C3 i=0) :
    Module.finrank K (nativeKoszul (Q := Q) C1 C2 C3).range ≤ 2*G.card := by
  classical
  have he : (∑ i ∈ G,koszulTerm T C1 C2 C3 i) = nativeKoszul (Q := Q) C1 C2 C3 := by
    rw [← nativeKoszul_sum h]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    obtain ⟨h1,h2,h3⟩ := hz i hnot
    apply LinearMap.ext
    intro B
    change ((-T.gamma C3 i*T.beta B.2.1 i+T.gamma C2 i*T.beta B.2.2 i) • T.U i,
      (T.gamma C3 i*T.beta B.1 i-T.gamma C1 i*T.beta B.2.2 i) • T.U i,
      (-T.gamma C2 i*T.beta B.1 i+T.gamma C1 i*T.beta B.2.1 i) • T.U i) = _
    simp [h1,h2,h3]
  rw [← he]
  exact le_trans (rank_sum_le G _) (by
    calc
      _ ≤ ∑ i ∈ G,2 := Finset.sum_le_sum (fun i hi => koszulTerm_rank T C1 C2 C3 i)
      _ = _ := by simp [mul_comm])

#print axioms skew3_rank_le
#print axioms rank_sum_le
#print axioms koszulTerm_rank
#print axioms nativeKoszul_sum
#print axioms nativeKoszul_rank_upper
end M3Native
