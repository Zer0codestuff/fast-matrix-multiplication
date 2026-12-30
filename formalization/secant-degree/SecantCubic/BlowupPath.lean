import SecantCubic.BlowupImage

/-!
# A path argument for full substitution

Take the span U of the terminal blocks of kernel vectors of finite lower
triangular blow-ups with constant diagonal B. It contains ker B. If every
generator sends each terminal block into im B, one extra block makes its
preimage terminal. Consequently the entire expanded matrix space sends U
into B(U). This contradicts non-shrinking if B is singular.
-/

noncomputable section

namespace SecantCubic
open Finset Matrix Module
open scoped Kronecker Classical

variable {h l t : ℕ} {A : Fin l → Matrix (Fin h) (Fin h) ℂ}
  {B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ}

def LowerTriBlowup.last (L : LowerTriBlowup A t B) : Fin L.N :=
  ⟨L.N - 1, Nat.sub_lt L.hN one_pos⟩

private def terminals (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (B : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ) : Set (Fin h × Fin t → ℂ) :=
  {v | ∃ (L : LowerTriBlowup A t B) (w : Fin L.N × (Fin h × Fin t) → ℂ),
    L.mat *ᵥ w = 0 ∧ (fun s => w (L.last, s)) = v}

private theorem terminal_single (Z : Fin l → Matrix (Fin t) (Fin t) ℂ)
    (hZ : B = blowup A Z) (v : Fin h × Fin t → ℂ) (hv : B *ᵥ v = 0) :
    v ∈ terminals A B := by
  subst B
  refine ⟨⟨1, le_rfl, fun j => Matrix.of fun p q => Z j p.2 q.2,
    fun _ => rfl, fun p q hpq => by omega⟩, fun ⟨_, s⟩ => v s, ?_, rfl⟩
  funext ⟨p, i, a⟩
  simpa [LowerTriBlowup.mat, mulVec, dotProduct, blowup, Matrix.sum_apply,
    Fintype.sum_prod_type] using congrFun hv (i, a)

private theorem terminal_append (Z : Fin l → Matrix (Fin t) (Fin t) ℂ)
    (hZ : B = blowup A Z) {v u : Fin h × Fin t → ℂ} (hv : v ∈ terminals A B)
    (j : Fin l) (a b : Fin t)
    (hu : B *ᵥ u = (A j ⊗ₖ Matrix.single a b (1 : ℂ)) *ᵥ v) :
    u ∈ terminals A B := by
  obtain ⟨L, w, hw, rfl⟩ := hv
  let link (i : Fin l) (p : Fin L.N) : Matrix (Fin t) (Fin t) ℂ :=
    if p = L.last ∧ i = j then -Matrix.single a b 1 else 0
  let Y (i : Fin l) : Matrix (Fin (L.N+1) × Fin t) (Fin (L.N+1) × Fin t) ℂ :=
    Matrix.of fun r s =>
      Fin.lastCases (motive := fun _ => ℂ)
        (Fin.lastCases (motive := fun _ => ℂ) (Z i r.2 s.2)
          (fun q => link i q r.2 s.2) s.1)
        (fun p => Fin.lastCases (motive := fun _ => ℂ) 0
          (fun q => L.Z i (p, r.2) (q, s.2)) s.1) r.1
  let L' : LowerTriBlowup A t B :=
    { N := L.N + 1
      hN := Nat.succ_pos _
      Z := Y
      hdiag := by
        intro p
        refine Fin.lastCases ?_ (fun q => ?_) p
        · conv_rhs => rw [hZ]
          ext ⟨k, r⟩ ⟨m, s⟩
          simp [Y, blowup, Matrix.sum_apply]
        · simpa [Y] using L.hdiag q
      hupper := by
        intro p q
        refine Fin.lastCases ?_ (fun p' => ?_) p
        · intro hpq; exact (Nat.not_lt.mpr (Nat.le_of_lt_succ q.isLt) hpq).elim
        · refine Fin.lastCases ?_ (fun q' => ?_) q
          · intros; simp [Y]
          · intro hpq i r s
            simpa [Y] using L.hupper p' q' hpq i r s }
  let w' : Fin (L.N+1) × (Fin h × Fin t) → ℂ :=
    fun p => Fin.lastCases (motive := fun _ => ℂ) (u p.2) (fun q => w (q, p.2)) p.1
  refine ⟨L', w', ?_, ?_⟩
  · funext ⟨p, k, r⟩
    change (L'.mat *ᵥ w') (p, k, r) = 0
    change Fin (L.N+1) at p
    refine Fin.lastCases ?_ (fun p' => ?_) p
    · simp only [mulVec, dotProduct, Fintype.sum_prod_type, L', LowerTriBlowup.mat,
        Matrix.of_apply, Y, Fin.sum_univ_castSucc, w', Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single L.last]
      · have he := congrFun hu (k, r)
        conv_lhs at he => rw [hZ]
        simp only [blowup, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
          kronecker_apply] at he
        have hlink (i : Fin l) (y : Fin t) :
            link i L.last r y = if i = j then -(Matrix.single a b (1 : ℂ) r y) else 0 := by
          by_cases h : i = j <;> simp [link, h]
        simp only [hlink, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_neg,
          neg_mul, sum_neg_distrib, he, neg_add_cancel]
      · intro q _ hq
        simp [link, hq]
      · exact fun h => (h (mem_univ _)).elim
    · have hp := congrFun hw (p', k, r)
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, L', LowerTriBlowup.mat,
        Matrix.of_apply, Y, Fin.sum_univ_castSucc, w', Fin.lastCases_last, Fin.lastCases_castSucc,
        mul_zero, sum_const_zero, zero_mul, add_zero]
      simpa only [mulVec, dotProduct, Fintype.sum_prod_type, LowerTriBlowup.mat, of_apply,
        Pi.zero_apply] using hp
  · funext s
    change Fin.lastCases (motive := fun _ => ℂ) (u s) (fun q => w (q, s)) (Fin.last L.N) = _
    simp

theorem terminal_escape (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (hns : NoShrunkSubspace A) (Z : Fin l → Matrix (Fin t) (Fin t) ℂ)
    (hrk : (blowup A Z).rank < h * t) :
    let B := blowup A Z
    ∃ (j : Fin l) (a b : Fin t) (L : LowerTriBlowup A t B)
        (w : Fin L.N × (Fin h × Fin t) → ℂ), L.mat *ᵥ w = 0 ∧
      (A j ⊗ₖ Matrix.single a b (1 : ℂ)) *ᵥ (fun s => w (L.last, s)) ∉ B.mulVecLin.range := by
  intro B
  by_contra! hstay
  let U := Submodule.span ℂ (terminals A B)
  let f := B.mulVecLin.comp U.subtype
  have himg : (⨆ (j : Fin l) (a : Fin t) (b : Fin t),
      U.map (A j ⊗ₖ Matrix.single a b (1 : ℂ)).mulVecLin) ≤ LinearMap.range f := by
    refine iSup_le fun j => iSup_le fun a => iSup_le fun b => ?_
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro v hv
    have hex : (A j ⊗ₖ Matrix.single a b (1 : ℂ)) *ᵥ v ∈ B.mulVecLin.range := by
      obtain ⟨L, w, hw, rfl⟩ := hv
      exact hstay j a b L w hw
    obtain ⟨u, hu⟩ := hex
    exact ⟨⟨u, Submodule.subset_span (terminal_append Z rfl hv j a b hu)⟩, hu⟩
  have hdim := (noShrunk_blowup A hns t U).trans (Submodule.finrank_mono himg)
  have he := LinearMap.finrank_range_add_finrank_ker f
  have hbot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx
    have hu : x ∈ U := Submodule.subset_span (terminal_single Z rfl x hx0)
    have hx' : (⟨x, hu⟩ : U) ∈ LinearMap.ker f := LinearMap.mem_ker.mpr hx0
    rw [hbot, Submodule.mem_bot] at hx'
    exact congrArg Subtype.val hx'
  have heq : B.rank = Fintype.card (Fin h × Fin t) :=
    rank_of_det_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det B).mp
      (mulVec_injective_iff_isUnit.mp hinj)))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at heq
  exact hrk.ne heq

end SecantCubic
