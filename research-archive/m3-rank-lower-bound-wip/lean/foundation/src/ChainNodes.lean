import AnchorSelection
import AffineNodes
/-! Diagonal predecessor-chain geometry: finite node count and the affine
multiplier law, without finding an explicit Lagrange basis. -/
open scoped BigOperators
namespace M3Pointcap
open M3Foundation Polynomial
variable {K I X : Type*} [Field K] [Fintype I] [AddCommGroup X] [Module K X]

noncomputable def activeNodes (m v : I→K) : Finset K := by classical exact (wordSupport v).image m
noncomputable def nodeMask (m v : I→K) (a : K) : I→K := by classical exact fun i=>if m i=a then v i else 0
noncomputable def nodeSpan (m v : I→K) : Submodule K (I→K) :=
  Submodule.span K (Set.range (fun a : ↥(activeNodes m v)=>nodeMask m v a.val))

theorem diagonal_iterate (m : I→K) (hm : ∀ i,m i≠0) (v : I→K) (n : ℕ) (i : I) :
    (((diagonalEquiv m hm)^[n]) v) i=(m i)^n*v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change m i*(((diagonalEquiv m hm)^[n]) v) i=_
    rw [ih,pow_succ]
    ring

theorem orbitSpan_iter_mem (T : (I→K)≃ₗ[K] (I→K)) (v : I→K)
    (n j : ℕ) (hj : j<n) : (T^[j]) v∈orbitSpan T v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j=n
    · subst j
      exact (le_sup_right : K ∙ ((T^[n]) v)≤orbitSpan T v n⊔K ∙ ((T^[n]) v)) (Submodule.subset_span (by simp))
    · exact orbitSpan_le_succ T v n (ih (by omega))

theorem orbitSpan_succ_eq_sup_map (T : (I→K)≃ₗ[K] (I→K)) (v : I→K)
    (n : ℕ) (hn : 0<n) :
    orbitSpan T v (n+1)=orbitSpan T v n⊔(orbitSpan T v n).map T.toLinearMap := by
  apply le_antisymm
  · change orbitSpan T v n⊔K ∙ ((T^[n]) v)≤_
    apply sup_le le_sup_left
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply (le_sup_right : (orbitSpan T v n).map T.toLinearMap≤_)
    refine ⟨(T^[n-1]) v,orbitSpan_iter_mem T v n (n-1) (by omega),?_⟩
    change T ((T^[n-1]) v)=(T^[n]) v
    rw [← Function.iterate_succ_apply' (T : (I→K)→I→K)]
    rw [show (n-1).succ=n by omega]
  · exact sup_le (orbitSpan_le_succ T v n) (orbitSpan_map_le_succ T v n)

theorem diagonal_orbit_mem_nodeSpan (m : I→K) (hm : ∀ i,m i≠0) (v : I→K) (j : ℕ) :
    (((diagonalEquiv m hm)^[j]) v)∈nodeSpan m v := by
  classical
  have he : (∑ a : ↥(activeNodes m v),(a.val)^j • nodeMask m v a.val)=(((diagonalEquiv m hm)^[j]) v) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,diagonal_iterate]
    by_cases hi : v i=0
    · simp [nodeMask,hi]
    · let a : ↥(activeNodes m v) := ⟨m i,Finset.mem_image.mpr ⟨i,(mem_wordSupport _ _).mpr hi,rfl⟩⟩
      rw [Finset.sum_eq_single a]
      · simp [nodeMask,a]
      · intro b hb hba
        have hn : m i≠b.val := fun he=>hba (Subtype.ext he.symm)
        simp [nodeMask,hn]
      · simp
  rw [← he]
  exact Submodule.sum_mem _ (fun a ha=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩))

theorem nodeSpan_invariant (p : I→X→ₗ[K] K) (m v : I→K)
    (hsep : ∀ i j,m i=m j→p i=p j) : DiagInvariant p (nodeSpan m v) := by
  classical
  intro u x hx
  have hle : (nodeSpan m v).map (diagonalLin (fun i=>p i u))≤nodeSpan m v := by
    rw [nodeSpan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro y ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp a.property
    have he : diagonalLin (fun i=>p i u) (nodeMask m v a.val)=p i u • nodeMask m v a.val := by
      funext j
      by_cases hj : m j=a.val
      · have hpi := hsep j i (hj.trans hei.symm)
        simp [diagonalLin,nodeMask,hj,hpi]
      · simp [diagonalLin,nodeMask,hj]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  exact hle ⟨x,hx,rfl⟩

theorem orbitSpan_poly_rep (m : I→K) (hm : ∀ i,m i≠0) (v : I→K) (n : ℕ)
    (x : I→K) (hx : x∈orbitSpan (diagonalEquiv m hm) v (n+1)) :
    ∃ p : K[X],p.natDegree≤n ∧ ∀ i,x i=p.eval (m i)*v i := by
  induction n generalizing x with
  | zero =>
    change x∈(⊥ : Submodule K (I→K))⊔K ∙ v at hx
    rw [bot_sup_eq] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨C c,by simp,fun i=>by simp⟩
  | succ n ih =>
    change x∈orbitSpan (diagonalEquiv m hm) v (n+1)⊔K ∙ (((diagonalEquiv m hm)^[n+1]) v) at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨p,hp,hpi⟩ := ih a ha
    refine ⟨p+C c*Polynomial.X^(n+1),?_,fun i=>?_⟩
    · apply natDegree_add_le_of_degree_le (by omega)
      exact natDegree_mul_le.trans (by simp)
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hpi,diagonal_iterate,eval_add,eval_mul,eval_C,eval_pow,eval_X]
      ring

/-- The active node count exceeds the degree window. Every other mask is
affine in the separating multiplier on that whole active support. -/
theorem critical_chain_affine (p : I→X→ₗ[K] K) (m v : I→K)
    (hm : ∀ i,m i≠0) (hsep : ∀ i j,m i=m j→p i=p j)
    (ell : ℕ) (hell : 0<ell) (D E : Submodule K (I→K))
    (hD : orbitSpan (diagonalEquiv m hm) v ell=D)
    (hE : orbitSpan (diagonalEquiv m hm) v (ell+1)=E)
    (hEd : Module.finrank K E=ell+1)
    (hmap : ∀ u x,x∈D→diagonalLin (fun i=>p i u) x∈E)
    (hnot : ¬DiagInvariant p E) :
    ell+1<(activeNodes m v).card ∧
      ∀ u,∃ a b : K,∀ i,v i≠0→p i u=a*m i+b := by
  classical
  have hEN : E≤nodeSpan m v := by
    rw [← hE]
    exact orbitSpan_le_of_iterates _ _ _ _ (fun j hj=>diagonal_orbit_mem_nodeSpan m hm v j)
  have hcard : ell+1<(activeNodes m v).card := by
    by_contra hn
    have hf := finrank_range_le_card (R := K) (fun a : ↥(activeNodes m v)=>nodeMask m v a.val)
    rw [Fintype.card_coe] at hf
    change Module.finrank K (nodeSpan m v)≤(activeNodes m v).card at hf
    have he := Submodule.eq_of_le_of_finrank_le hEN (by omega)
    exact hnot (he.symm ▸ nodeSpan_invariant p m v hsep)
  refine ⟨hcard,fun u=>?_⟩
  have hvD : v∈D := hD ▸ orbitSpan_v_mem (diagonalEquiv m hm) v ell hell
  obtain ⟨g,hg,hgv⟩ := orbitSpan_poly_rep m hm v ell _ (hE.symm ▸ hmap u v hvD)
  let N := ↥(activeNodes m v)
  have hwindow : ∀ j<ell,∃ q : K[X],q.natDegree≤ell ∧
      ∀ a : N,(g*Polynomial.X^j).eval a.val=q.eval a.val := by
    intro j hj
    have hDj : (((diagonalEquiv m hm)^[j]) v)∈D := hD ▸ orbitSpan_iter_mem _ v ell j hj
    obtain ⟨q,hq,hqv⟩ := orbitSpan_poly_rep m hm v ell _ (hE.symm ▸ hmap u _ hDj)
    refine ⟨q,hq,fun a=>?_⟩
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp a.property
    have hiv := (mem_wordSupport _ _).mp hi
    have hg' := hgv i
    change p i u*v i=g.eval (m i)*v i at hg'
    have he := mul_right_cancel₀ hiv hg'
    have hq' := hqv i
    change p i u*(((diagonalEquiv m hm)^[j]) v) i=q.eval (m i)*v i at hq'
    rw [diagonal_iterate,← mul_assoc] at hq'
    have hq'' := mul_right_cancel₀ hiv hq'
    rw [← hei,eval_mul,eval_pow,eval_X,← he,hq'']
  have hnodes : ell+1<Fintype.card N := by rw [Fintype.card_coe]; exact hcard
  obtain ⟨a,b,hab⟩ := affine_multiplier_values (fun a : N=>a.val) Subtype.val_injective ell hell hnodes g hg hwindow
  refine ⟨a,b,fun i hi=>?_⟩
  have he := hgv i
  change p i u*v i=g.eval (m i)*v i at he
  rw [mul_right_cancel₀ hi he]
  exact hab ⟨m i,Finset.mem_image.mpr ⟨i,(mem_wordSupport _ _).mpr hi,rfl⟩⟩

#print axioms diagonal_iterate
#print axioms orbitSpan_poly_rep
#print axioms critical_chain_affine
end M3Pointcap
