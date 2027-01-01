import SecondConductorPhysical
/-! Native second-conductor response-span budget: the matrix-valued
coordinate contraction has M² in its kernel and one direct copy of each
physical response per output column in its range. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable def MatrixTape.secondSpanMap (T : MatrixTape K P Q S I) (eta : Q → K) :
    (I → K) →ₗ[K] (T.secondZ eta →ₗ[K] Matrix S P K) where
  toFun w := {
    toFun z := ∑ i, (w i * z.val i) • T.W i
    map_add' z z' := by
      change (∑ i, (w i * (z.val i+z'.val i)) • T.W i) = _
      simp [mul_add,add_smul,Finset.sum_add_distrib]
    map_smul' c z := by
      change (∑ i, (w i * (c*z.val i)) • T.W i) = _
      simp [Finset.smul_sum,smul_smul,mul_left_comm] }
  map_add' w w' := by
    apply LinearMap.ext
    intro z
    change (∑ i, ((w i+w' i)*z.val i) • T.W i) =
      (∑ i, (w i*z.val i) • T.W i) + ∑ i, (w' i*z.val i) • T.W i
    simp [add_mul,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by
    apply LinearMap.ext
    intro z
    change (∑ i, ((c*w i)*z.val i) • T.W i) =
      c • ∑ i, (w i*z.val i) • T.W i
    simp [Finset.smul_sum,smul_smul,mul_assoc]

noncomputable def columnEmbed (v : P → K) : (S → K) →ₗ[K] Matrix S P K where
  toFun w := Matrix.vecMulVec w v
  map_add' a b := by
    ext s p
    simp [Matrix.vecMulVec_apply,add_mul]
  map_smul' c a := by
    ext s p
    simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

noncomputable def outerResponse {Z : Type*} [AddCommGroup Z] [Module K Z]
    (v : P → K) : (Z →ₗ[K] (S → K)) →ₗ[K] (Z →ₗ[K] Matrix S P K) where
  toFun r := (columnEmbed v).comp r
  map_add' a b := by
    apply LinearMap.ext
    intro z
    simp
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    simp

theorem outerResponse_apply {Z : Type*} [AddCommGroup Z] [Module K Z]
    (v : P → K) (r : Z →ₗ[K] (S → K)) (z : Z) :
    outerResponse v r z = Matrix.vecMulVec (r z) v := rfl

noncomputable def MatrixTape.BrentExact.secondResponseSpace [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Submodule K (T.secondZ eta →ₗ[K] (S → K)) :=
  Submodule.span K (Set.range fun x : (P → K) × (Q → K) =>
    h.secondResponse eta x.1 x.2)

theorem MatrixTape.BrentExact.outerResponse_mem_secondSpan [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (v : P → K) (r : h.secondResponseSpace eta) :
    outerResponse v (r : T.secondZ eta →ₗ[K] (S → K)) ∈ (T.secondSpanMap eta).range := by
  have hle : h.secondResponseSpace eta ≤
      (T.secondSpanMap eta).range.comap (outerResponse v) := by
    apply Submodule.span_le.mpr
    rintro r ⟨⟨u,theta⟩,rfl⟩
    refine ⟨(fun i => T.alpha (Matrix.vecMulVec theta v) i * T.maskLin eta u i),?_⟩
    apply LinearMap.ext
    intro z
    exact h.second_native_outer eta u v theta z
  exact hle r.property

noncomputable def combinedColumns {Z : Type*} [AddCommGroup Z] [Module K Z]
    [DecidableEq P] (R : Submodule K (Z →ₗ[K] (S → K))) :
    (P → R) →ₗ[K] (Z →ₗ[K] Matrix S P K) where
  toFun x := ∑ p, outerResponse (Pi.single p (1:K)) (x p : Z →ₗ[K] (S → K))
  map_add' x y := by
    change (∑ p, outerResponse (Pi.single p (1:K))
      ((x p : Z →ₗ[K] (S → K))+(y p : Z →ₗ[K] (S → K)))) = _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ p, outerResponse (Pi.single p (1:K)) (c • (x p : Z →ₗ[K] (S → K)))) = _
    simp only [map_smul,← Finset.smul_sum]
    rfl

theorem combinedColumns_apply {Z : Type*} [AddCommGroup Z] [Module K Z]
    [DecidableEq P] (R : Submodule K (Z →ₗ[K] (S → K))) (x : P → R)
    (z : Z) (s : S) (p : P) :
    combinedColumns R x z s p = (x p : Z →ₗ[K] (S → K)) z s := by
  change ((∑ q, outerResponse (Pi.single q (1:K)) (x q : Z →ₗ[K] (S → K))) z) s p = _
  simp [LinearMap.sum_apply,Matrix.sum_apply,outerResponse_apply,
    Matrix.vecMulVec_apply,Pi.single_apply,mul_ite]

theorem combinedColumns_injective {Z : Type*} [AddCommGroup Z] [Module K Z]
    [DecidableEq P] (R : Submodule K (Z →ₗ[K] (S → K))) :
    Function.Injective (combinedColumns (P := P) R) := by
  intro x y he
  funext p
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  funext s
  have hh := congrArg (fun f : Z →ₗ[K] Matrix S P K => f z s p) he
  simpa only [combinedColumns_apply] using hh

theorem MatrixTape.BrentExact.response_finrank_le_secondSpan [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Fintype.card P * Module.finrank K (h.secondResponseSpace eta) ≤
      Module.finrank K (T.secondSpanMap eta).range := by
  classical
  let R := h.secondResponseSpace eta
  let g := combinedColumns (P := P) R
  have hg : g.range ≤ (T.secondSpanMap eta).range := by
    rintro w ⟨x,rfl⟩
    exact Submodule.sum_mem _ (fun p hp =>
      h.outerResponse_mem_secondSpan eta (Pi.single p 1) (x p))
  letI : Module.Free K R := Module.Free.of_divisionRing K R
  letI : ∀ p : P, Module.Free K R := fun _ => Module.Free.of_divisionRing K R
  have hdim := LinearMap.finrank_range_of_inj (f := g) (combinedColumns_injective R)
  have hle := Submodule.finrank_mono hg
  have hpi : Module.finrank K (P → R) = Fintype.card P * Module.finrank K R := by
    rw [Module.finrank_pi_fintype (R := K) (ι := P) (M := fun _ => R)]
    simp
  rw [hdim,hpi] at hle
  exact hle

theorem MatrixTape.BrentExact.mask_square_le_secondSpan_ker [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    productSpan (T.maskSpace eta) (T.maskSpace eta) ≤ (T.secondSpanMap eta).ker := by
  apply Submodule.span_le.mpr
  rintro w ⟨m,hm,n,hn,rfl⟩
  obtain ⟨u,rfl⟩ := hm
  obtain ⟨v,rfl⟩ := hn
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  have hh := h.second_native_outer eta u v eta z
  have hz := h.secondRep_zero eta u z
  rw [h.secondResponse_apply,hz] at hh
  have he : Matrix.vecMulVec (0 : S → K) v = 0 := by ext s p; simp [Matrix.vecMulVec_apply]
  rw [he] at hh
  change (∑ i, ((T.maskLin eta u i * T.maskLin eta v i)*z.val i) • T.W i) = 0
  have ha : T.alpha (Matrix.vecMulVec eta v) = T.maskLin eta v := rfl
  rw [ha] at hh
  simpa [mul_comm,mul_assoc,mul_left_comm] using hh

theorem MatrixTape.BrentExact.secondResponse_budget [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Fintype.card P * Module.finrank K (h.secondResponseSpace eta) +
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))
      ≤ Fintype.card I := by
  have hr := h.response_finrank_le_secondSpan eta
  have hk := Submodule.finrank_mono (h.mask_square_le_secondSpan_ker eta)
  have hdim := LinearMap.finrank_range_add_finrank_ker (T.secondSpanMap eta)
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  omega

#print axioms MatrixTape.BrentExact.response_finrank_le_secondSpan
#print axioms MatrixTape.BrentExact.mask_square_le_secondSpan_ker
#print axioms MatrixTape.BrentExact.secondResponse_budget
end M3Foundation
