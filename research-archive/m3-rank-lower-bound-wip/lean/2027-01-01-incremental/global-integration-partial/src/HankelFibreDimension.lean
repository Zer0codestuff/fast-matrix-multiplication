import MovingHankelFibre
import PolynomialResponseMultiplicity

/-! Exact affine fibre dimensions of the moving native Hankel bank.
For rank five, all but at most five affine nodes have a unique
normal vanishing at the conic vector, namely the short kernel
times z−t. The exceptional set is a nonzero polynomial of degree
at most five. No algebraic curve classification is used here. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {F:Type*} [Field F]

def linearVeronesePolynomial (l:(Fin 6→F)→ₗ[F]F) : F[X] :=
  ∑ j:Fin 6,C (l (Pi.single j 1))*X^j.val

theorem linearVeronesePolynomial_eval (l:(Fin 6→F)→ₗ[F]F) (t:F):
    (linearVeronesePolynomial l).eval t=l (veronese6 t) := by
  have he:(∑ j:Fin 6,t^j.val • Pi.single j (1:F))=veronese6 t:=by
    funext j
    simp [veronese6,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [←he,map_sum]
  change (Polynomial.evalRingHom t) (linearVeronesePolynomial l)=_
  rw [linearVeronesePolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul,map_pow,map_smul]
  change (Polynomial.C (l (Pi.single j 1))).eval t*(Polynomial.X:Polynomial F).eval t^j.val=t^j.val • l (Pi.single j 1)
  simp [smul_eq_mul,mul_comm]

theorem linearVeronesePolynomial_coeff (l:(Fin 6→F)→ₗ[F]F) (j:Fin 6):
    (linearVeronesePolynomial l).coeff j.val=l (Pi.single j 1) := by
  rw [linearVeronesePolynomial,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul_X_pow,Fin.val_inj]

theorem linearVeronesePolynomial_nonzero (l:(Fin 6→F)→ₗ[F]F) (hl:l≠0):
    linearVeronesePolynomial l≠0 := by
  intro hz
  have h0(j:Fin 6):l (Pi.single j 1)=0:=by
    rw [←linearVeronesePolynomial_coeff,hz,coeff_zero]
  apply hl
  apply LinearMap.ext
  intro x
  have he:(∑ j:Fin 6,x j • Pi.single j (1:F))=x:=by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [←he,map_sum]
  simp [map_smul,h0]

theorem linearVeronesePolynomial_degree (l:(Fin 6→F)→ₗ[F]F):
    (linearVeronesePolynomial l).natDegree≤5 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [linearVeronesePolynomial,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  simp [Polynomial.coeff_C_mul_X_pow,show k≠j.val from by omega]

theorem hankel_rank_five_exception_bound
    (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5)
    {n:Nat} (t:Fin n→F) (ht:Function.Injective t):
    (Finset.univ.filter (fun j=>veronese6 (t j)∈(movingHankel6 r).mulVecLin.range)).card≤5 := by
  classical
  let R:=(movingHankel6 r).mulVecLin.range
  have hR:R≠⊤:=by
    intro hz
    have hh:Module.finrank F R=5:=by rw [Matrix.finrank_range_mulVecLin,hr]
    rw [hz,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  obtain ⟨x,hx⟩:∃ x:Fin 6→F,x∉R:=by
    by_contra! h
    exact hR (top_le_iff.mp (fun _ _=>h _))
  obtain ⟨l,hl,hker⟩:=Submodule.exists_le_ker_of_notMem hx
  have hl0:l≠0:=by intro hz;apply hl;rw [hz];rfl
  let p:=linearVeronesePolynomial l
  let S:=Finset.univ.filter (fun j=>veronese6 (t j)∈R)
  have hsub:S.image t⊆p.roots.toFinset:=by
    intro v hv
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hv
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (linearVeronesePolynomial_nonzero l hl0)).mpr
    change p.eval (t j)=0
    rw [linearVeronesePolynomial_eval]
    exact LinearMap.mem_ker.mp (hker ((Finset.mem_filter.mp hj).2))
  have hs:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S ht] at hs
  have hh: p.roots.toFinset.card≤p.natDegree:=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  exact (hs.trans hh).trans (linearVeronesePolynomial_degree l)

theorem nonexceptional_normal_fibre
    (r:Fin 7→Fin 3→F) (t:F)
    (ht:veronese6 t∉(movingHankel6 r).mulVecLin.range):
    (movingHankel5 r).mulVecLin.ker⊓(evalLong t).ker=
      (movingHankel6 r).mulVecLin.ker.map (rootFactorLin t) := by
  rw [normal_fibre_exact]
  congr 1
  apply le_antisymm
  · intro x hx
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
    by_cases hc0:c=0
    · apply LinearMap.mem_ker.mpr
      simpa [hc0] using hc.symm
    · exfalso
      apply ht
      refine ⟨c⁻¹ • x,?_⟩
      rw [map_smul,←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  · intro x hx
    change (movingHankel6 r).mulVecLin x∈F∙veronese6 t
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _

theorem nonexceptional_normal_fibre_dim
    (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5) (t:F)
    (ht:veronese6 t∉(movingHankel6 r).mulVecLin.range):
    Module.finrank F ↥((movingHankel5 r).mulVecLin.ker⊓(evalLong t).ker)=1 := by
  rw [nonexceptional_normal_fibre r t ht,
    ←(Submodule.equivMapOfInjective _ (rootFactorLin_injective t) (movingHankel6 r).mulVecLin.ker).finrank_eq]
  have hh:=(movingHankel6 r).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hr,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at hh
  omega

set_option pp.fullNames true
#print axioms linearVeronesePolynomial_eval
#print axioms linearVeronesePolynomial_coeff
#print axioms linearVeronesePolynomial_nonzero
#print axioms linearVeronesePolynomial_degree
#print axioms hankel_rank_five_exception_bound
#print axioms nonexceptional_normal_fibre
#print axioms nonexceptional_normal_fibre_dim
end M3Integration
