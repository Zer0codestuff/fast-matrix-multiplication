import TrilinearCentroid
/-! A corank-one 2×2 block matrix with pairwise commuting entries has a
nonzero decomposable kernel vector. -/
open scoped BigOperators
namespace M3Foundation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def pairBlock (A B C D : Module.End K V) : Module.End K (V × V) where
  toFun x := (A x.1 + B x.2, C x.1 + D x.2)
  map_add' x y := by
    apply Prod.ext <;> simp [map_add,add_assoc,add_left_comm,add_comm]
  map_smul' a x := by
    apply Prod.ext <;> simp [map_smul,smul_add]

theorem pairBlock_diag_commute_apply (A B C D T : Module.End K V)
    (hA : Commute T A) (hB : Commute T B) (hC : Commute T C) (hD : Commute T D)
    (x : V × V) :
    pairBlock A B C D (T x.1,T x.2) = (T (pairBlock A B C D x).1,T (pairBlock A B C D x).2) := by
  have ha (v : V) : A (T v) = T (A v) := LinearMap.congr_fun hA.eq.symm v
  have hb (v : V) : B (T v) = T (B v) := LinearMap.congr_fun hB.eq.symm v
  have hc (v : V) : C (T v) = T (C v) := LinearMap.congr_fun hC.eq.symm v
  have hd (v : V) : D (T v) = T (D v) := LinearMap.congr_fun hD.eq.symm v
  apply Prod.ext
  · change A (T x.1) + B (T x.2) = T (A x.1+B x.2)
    rw [ha,hb,map_add]
  · change C (T x.1) + D (T x.2) = T (C x.1+D x.2)
    rw [hc,hd,map_add]

theorem smul_pair_zero_of_independent (u v : V) (hu : u≠0) (hv : v∉K∙u)
    (a b : K) (he : a•u+b•v=0) : a=0 ∧ b=0 := by
  have hz : b=0 := by
    by_contra hb
    have hmem : b • v ∈ K ∙ u := by
      have h : b•v=-(a•u) := eq_neg_of_add_eq_zero_right he
      rw [h]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact hv ((Submodule.smul_mem_iff _ hb).mp hmem)
  rw [hz,zero_smul,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right hu,hz⟩

theorem commuting_pairBlock_corank_one_pure [FiniteDimensional K V]
    (A B C D : Module.End K V)
    (hcomm : ∀ S ∈ ({A,B,C,D} : Set (Module.End K V)),
      ∀ T ∈ ({A,B,C,D} : Set (Module.End K V)), Commute S T)
    (hd : Module.finrank K (pairBlock A B C D).ker = 1) :
    ∃ u : V, ∃ a b : K, u≠0 ∧ (a≠0 ∨ b≠0) ∧
      pairBlock A B C D (a•u,b•u)=0 := by
  classical
  let H := pairBlock A B C D
  -- select a kernel generator using its one-dimensionality.
  have hKn : H.ker ≠ ⊥ := by
    intro hz
    change Module.finrank K H.ker=1 at hd
    rw [hz,finrank_bot] at hd
    omega
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hKn
  obtain ⟨u,v⟩ := x
  have hspan : H.ker = K ∙ (u,v) := eq_span_singleton_of_mem_of_finrank_eq_one hd hx hx0
  by_cases hu : u=0
  · subst u
    have hv : v≠0 := by intro hz; apply hx0; simp [hz]
    exact ⟨v,0,1,hv,Or.inr one_ne_zero,by simpa using hx⟩
  · by_cases hv : v∈K∙u
    · obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨u,1,b,hu,Or.inl one_ne_zero,by simpa [hb] using hx⟩
    · have hsc (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V))) :
          ∃ a : K, T u=a•u ∧ T v=a•v := by
        have hm : (T u,T v) ∈ H.ker := by
          change pairBlock A B C D (T u,T v)=0
          have hh := pairBlock_diag_commute_apply A B C D T
            (hcomm T hT A (by simp)) (hcomm T hT B (by simp))
            (hcomm T hT C (by simp)) (hcomm T hT D (by simp)) (u,v)
          change pairBlock A B C D (u,v)=0 at hx
          rw [hh,hx]
          simp
        rw [hspan,Submodule.mem_span_singleton] at hm
        obtain ⟨a,ha⟩ := hm
        exact ⟨a,(congrArg Prod.fst ha).symm,(congrArg Prod.snd ha).symm⟩
      obtain ⟨a,ha,ha'⟩ := hsc A (by simp)
      obtain ⟨b,hb,hb'⟩ := hsc B (by simp)
      obtain ⟨c,hc,hc'⟩ := hsc C (by simp)
      obtain ⟨d,hd',hd''⟩ := hsc D (by simp)
      have he1 : a•u+b•v=0 := by
        have he := congrArg Prod.fst (show H (u,v)=0 from hx)
        simpa [H,pairBlock,ha,hb'] using he
      have he2 : c•u+d•v=0 := by
        have he := congrArg Prod.snd (show H (u,v)=0 from hx)
        simpa [H,pairBlock,hc,hd''] using he
      have hab := smul_pair_zero_of_independent u v hu hv a b he1
      have hcd := smul_pair_zero_of_independent u v hu hv c d he2
      have hu0 : (u,0) ∈ H.ker := by
        change pairBlock A B C D (u,0)=0
        apply Prod.ext
        · simp [pairBlock,ha,hab.1]
        · simp [pairBlock,hc,hcd.1]
      rw [hspan,Submodule.mem_span_singleton] at hu0
      obtain ⟨r,hr⟩ := hu0
      have hr1 := congrArg Prod.fst hr
      have hr2 := congrArg Prod.snd hr
      change r•u=u at hr1
      change r•v=0 at hr2
      have hrne : r≠0 := by intro hz; apply hu; simpa [hz] using hr1.symm
      have hv0 := (smul_eq_zero.mp hr2).resolve_left hrne
      exact False.elim (hv (by simpa [hv0]))

#print axioms commuting_pairBlock_corank_one_pure
end M3Foundation
