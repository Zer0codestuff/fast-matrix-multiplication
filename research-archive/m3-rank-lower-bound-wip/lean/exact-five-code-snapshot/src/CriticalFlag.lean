import CriticalPred

/-! A growth-one space has an invariant predecessor end and one finite
power chain.  The proof uses a first failing power, one at each strict
codimension-one predecessor step, not a polynomial module theorem. -/

namespace M3CriticalFive
variable {K I : Type*} [Field K] [Fintype I]

def powerSpan (x f : I→K) (d : ℕ) : Submodule K (I→K) :=
  Submodule.span K (Set.range (fun j : Fin d => x^(j:ℕ)*f))

theorem powerSpan_mono (x f : I→K) {a b : ℕ} (h : a≤b) :
    powerSpan x f a≤powerSpan x f b := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  exact Submodule.subset_span ⟨⟨i.val,lt_of_lt_of_le i.isLt h⟩,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem predecessor_stabilizes (S : Submodule K (I→K)) (x : I→K) :
    ∃ d : ℕ, predecessor S x d=predecessor S x (d+1) := by
  by_contra! h
  have hh (n : ℕ) : Module.finrank K (predecessor S x n)+n≤Module.finrank K S := by
    induction n with
    | zero =>
      change Module.finrank K S+0≤Module.finrank K S
      exact Nat.le_refl _
    | succ n ih =>
      have hlt : predecessor S x (n+1)<predecessor S x n :=
        lt_of_le_of_ne (predecessor_antitone S x (by omega)) (Ne.symm (h n))
      have hd:=Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hbad:=hh (Module.finrank K S+1)
  omega

structure GrowthFlag (S R : Submodule K (I→K)) (x : I→K) where
  d : ℕ
  d_pos : 0<d
  G : Submodule K (I→K)
  seed : I→K
  rank_sum : Module.finrank K G+d=Module.finrank K S
  invariant : ∀ v∈G,x*v∈G
  G_le : G≤S
  seed_mem : seed∈S
  outside : x^d*seed∉S
  span_S : S=G⊔powerSpan x seed d
  span_R : R=G⊔powerSpan x seed (d+1)

set_option backward.isDefEq.respectTransparency false in
theorem growth_flag_exists
    (S R : Submodule K (I→K)) (x : I→K)
    (hR : R=S⊔S.map (diagMul x)) (hd : Module.finrank K R=Module.finrank K S+1) :
    Nonempty (GrowthFlag S R x) := by
  classical
  have hSR : S≤R := hR ▸ le_sup_left
  have hx : ∀ v∈S,x*v∈R := by
    intro v hv
    rw [hR]
    exact (le_sup_right : S.map (diagMul x)≤_) ⟨v,hv,rfl⟩
  let d:=Nat.find (predecessor_stabilizes S x)
  have he : predecessor S x d=predecessor S x (d+1) :=
    Nat.find_spec (predecessor_stabilizes S x)
  have hn (n : ℕ) (hn : n<d) :
      predecessor S x n≠predecessor S x (n+1) :=
    Nat.find_min (predecessor_stabilizes S x) hn
  have hd0 : 0<d := by
    by_contra! h
    have hz : d=0 := by omega
    have hInv : ∀ v∈S,x*v∈S := by simpa [hz,predecessor] using predecessor_stable S x d he
    have hmap : S.map (diagMul x)≤S := by rintro _ ⟨v,hv,rfl⟩; exact hInv v hv
    have heq : R=S := by rw [hR,sup_eq_left.mpr hmap]
    rw [heq] at hd
    omega
  have hstep (n : ℕ) (hn' : n<d) :
      Module.finrank K (predecessor S x (n+1))+1 =
        Module.finrank K (predecessor S x n) := by
    have hh := predecessor_drop S R hSR x hx hd n
    have hl := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (predecessor_antitone S x (by omega)) (Ne.symm (hn n hn')))
    omega
  have hsum (n : ℕ) (hn' : n≤d) :
      Module.finrank K (predecessor S x n)+n=Module.finrank K S := by
    induction n with
    | zero =>
      change Module.finrank K S+0=Module.finrank K S
      rfl
    | succ n ih =>
      have hh:=hstep n (by omega)
      have hi:=ih (by omega)
      omega
  let G := predecessor S x d
  have hG : G≤S := predecessor_le S x d
  have hnear : G<predecessor S x (d-1) := by
    have h' := hn (d-1) (by omega)
    have hh : d-1+1=d := by omega
    rw [hh] at h'
    exact lt_of_le_of_ne (predecessor_antitone S x (by omega)) (Ne.symm h')
  obtain ⟨f,hf,hfn⟩:=exists_mem_notMem_of_lt hnear
  have hfS : f∈S := predecessor_le S x (d-1) hf
  have hfd : x^d*f∉S := by
    intro h
    apply hfn
    apply (mem_predecessor_iff S x f d).mpr
    intro j hj
    by_cases h' : j=d
    · simpa [h'] using h
    · exact (mem_predecessor_iff S x f (d-1)).mp hf j (by omega)
  have hmember (j : ℕ) (hj : j<d) :
      x^j*f∈predecessor S x (d-1-j) := by
    apply (mem_predecessor_iff S x _ _).mpr
    intro i hi
    rw [← mul_assoc,← pow_add]
    exact (mem_predecessor_iff S x f (d-1)).mp hf (i+j) (by omega)
  have hnon (j : ℕ) (hj : j<d) :
      x^j*f∉predecessor S x (d-j) := by
    intro h
    have hh := (mem_predecessor_iff S x _ _).mp h (d-j) le_rfl
    rw [← mul_assoc,← pow_add] at hh
    have he' : d-j+j=d := by omega
    rw [he'] at hh
    exact hfd hh
  have hstepSpan (j : ℕ) (hj : j<d) :
      predecessor S x (d-1-j)=predecessor S x (d-j)⊔K∙(x^j*f) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (predecessor_antitone S x (by omega))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hmember j hj)))
    rw [Submodule.finrank_sup_span_singleton (hnon j hj)]
    have hh:=hstep (d-1-j) (by omega)
    have he' : d-1-j+1=d-j := by omega
    rw [he'] at hh
    omega
  let F:=G⊔powerSpan x f d
  have hlevel (j : ℕ) (hj : j≤d) : predecessor S x (d-j)≤F := by
    induction j with
    | zero => simpa [G,F] using (le_sup_left : G≤G⊔powerSpan x f d)
    | succ j ih =>
      have hs:=hstepSpan j (by omega)
      have he' : d-(j+1)=d-1-j := by omega
      rw [he',hs]
      exact sup_le (ih (by omega)) ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((le_sup_right : powerSpan x f d≤F) (Submodule.subset_span ⟨⟨j,by omega⟩,rfl⟩)))
  have hS : S=F := by
    apply le_antisymm
    · have h:=hlevel d le_rfl
      simpa [predecessor] using h
    · apply sup_le hG
      apply Submodule.span_le.mpr
      rintro v ⟨j,rfl⟩
      exact predecessor_le S x _ (hmember j.val j.isLt)
  have hlast : x^d*f∈R := by
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    have hh:=hx _ (predecessor_le S x _ (hmember n (by omega)))
    simpa [hn,pow_succ',mul_assoc] using hh
  have hR' : R=S⊔K∙(x^d*f) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le hSR ((Submodule.span_singleton_le_iff_mem _ _).mpr hlast))
    rw [Submodule.finrank_sup_span_singleton hfd,hd]
  have hSpanR : R=G⊔powerSpan x f (d+1) := by
    apply le_antisymm
    · rw [hR',hS]
      exact sup_le (sup_le le_sup_left (le_trans (powerSpan_mono x f (by omega)) le_sup_right))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          ((le_sup_right : powerSpan x f (d+1)≤G⊔powerSpan x f (d+1)) (Submodule.subset_span ⟨⟨d,by omega⟩,rfl⟩)))
    · apply sup_le (hG.trans hSR)
      apply Submodule.span_le.mpr
      rintro v ⟨j,rfl⟩
      by_cases hj : j.val<d
      · exact hSR (predecessor_le S x _ (hmember j.val hj))
      · have he' : j.val=d := by omega
        simpa [he'] using hlast
  exact ⟨⟨d,hd0,G,f,hsum d le_rfl,predecessor_stable S x d he,hG,hfS,hfd,hS,hSpanR⟩⟩

#print axioms predecessor_stabilizes
#print axioms growth_flag_exists
end M3CriticalFive
