import NativeKoszul
/-! Exact rank defects of a compression of coordinate-diagonal maps.
A Jordan defect is bounded by the hidden dimension, not twice that
number; a commutator is bounded by twice that dimension. No tensor-rank
or genericity premise enters these reusable linear-algebra lemmas. -/
open scoped BigOperators
namespace M3Native
variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem compressed_defect_rank_bound (f : X→ₗ[K]Y) (g : Y→ₗ[K]X)
    (hgf : g.comp f=LinearMap.id) (D P : Y→ₗ[K]Y)
    (hPD : ∀ y,P (D y)=0) (hPfix : ∀ y∈D.ker,P y=y) (hPker : P.ker=D.range) :
    let A:=g.comp (D.comp f)
    Module.finrank K (A.ker⊓A.range : Submodule K X)≤Module.finrank K g.ker := by
  let A:=g.comp (D.comp f)
  let H : Submodule K X:=A.ker⊓A.range
  let W:=g.ker
  let J : Submodule K Y:=W⊓D.range
  let L:=(D.comp f).domRestrict H
  have hfg (x:X) : g (f x)=x := LinearMap.congr_fun hgf x
  have hf : Function.Injective f := by
    intro x y he
    rw [← hfg x,← hfg y,he]
  have hL : L.range≤J := by
    rintro y ⟨x,rfl⟩
    exact ⟨LinearMap.mem_ker.mp x.property.1,⟨f x.val,rfl⟩⟩
  let M := (f.comp H.subtype).domRestrict L.ker
  have hMi : Function.Injective M := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact hf he
  have hM : M.range≤W.map P := by
    rintro y ⟨x,rfl⟩
    have hx : D (f x.val.val)=0 := LinearMap.mem_ker.mp x.property
    obtain ⟨v,hv⟩:=x.val.property.2
    refine ⟨f x.val.val-D (f v),?_,?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub,hfg]
      change x.val.val-A v=0
      rw [hv,sub_self]
    · rw [map_sub,hPfix _ (LinearMap.mem_ker.mpr hx),hPD,sub_zero] <;> rfl
  have hLrank:=Submodule.finrank_mono hL
  have hMrank:=Submodule.finrank_mono hM
  rw [← (LinearEquiv.ofInjective M hMi).finrank_eq] at hMrank
  let P' := P.domRestrict W
  have hP'ker : P'.ker.map W.subtype=J := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.property,?_⟩
      rw [← hPker]
      exact hx
    · rintro ⟨hy,hD⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      change P y=0
      apply LinearMap.mem_ker.mp
      rw [hPker]
      exact hD
  have hP'k := (Submodule.equivMapOfInjective W.subtype Subtype.val_injective P'.ker).finrank_eq
  rw [hP'ker] at hP'k
  have hP'r : P'.range=W.map P := LinearMap.range_domRestrict _ _
  have hpdim:=LinearMap.finrank_range_add_finrank_ker P'
  rw [hP'r,hP'k] at hpdim
  have hldim:=LinearMap.finrank_range_add_finrank_ker L
  change Module.finrank K H≤Module.finrank K W
  omega

theorem range_sub_finrank_le (A B : X→ₗ[K]Y) :
    Module.finrank K (A-B).range≤Module.finrank K A.range+Module.finrank K B.range := by
  have hle : (A-B).range≤A.range⊔B.range := by
    rintro z ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨A x,⟨x,rfl⟩,-B x,?_,?_⟩
    · exact B.range.neg_mem ⟨x,rfl⟩
    · simp [LinearMap.sub_apply,sub_eq_add_neg]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem compressed_commutator_rank_bound (f : X→ₗ[K]Y) (g : Y→ₗ[K]X)
    (hgf : g.comp f=LinearMap.id) (D₁ D₂ : Y→ₗ[K]Y) (hc : D₁.comp D₂=D₂.comp D₁) :
    let A:=g.comp (D₁.comp f)
    let B:=g.comp (D₂.comp f)
    Module.finrank K (A.comp B-B.comp A).range≤2*Module.finrank K g.ker := by
  let A:=g.comp (D₁.comp f)
  let B:=g.comp (D₂.comp f)
  let W: Y→ₗ[K]Y:=LinearMap.id-f.comp g
  have hW : W.range≤g.ker := by
    rintro y ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change g (x-f (g x))=0
    have hh := LinearMap.congr_fun hgf (g x)
    change g (f (g x))=g x at hh
    rw [map_sub,hh,sub_self]
  have he : A.comp B-B.comp A=
      g.comp (D₂.comp (W.comp (D₁.comp f)))-g.comp (D₁.comp (W.comp (D₂.comp f))) := by
    apply LinearMap.ext
    intro x
    change g (D₁ (f (g (D₂ (f x)))))-g (D₂ (f (g (D₁ (f x)))))=
      g (D₂ (D₁ (f x)-f (g (D₁ (f x)))))-g (D₁ (D₂ (f x)-f (g (D₂ (f x)))))
    simp only [map_sub]
    have hh : D₁ (D₂ (f x))=D₂ (D₁ (f x)) := LinearMap.congr_fun hc (f x)
    rw [hh]
    abel
  change Module.finrank K (A.comp B-B.comp A).range≤_
  rw [he]
  have h1 : Module.finrank K (g.comp (D₂.comp (W.comp (D₁.comp f)))).range≤Module.finrank K W.range :=
    (rank_comp_le_right (D₂.comp (W.comp (D₁.comp f))) g).trans
      ((rank_comp_le_right (W.comp (D₁.comp f)) D₂).trans (rank_comp_le_left (D₁.comp f) W))
  have h2 : Module.finrank K (g.comp (D₁.comp (W.comp (D₂.comp f)))).range≤Module.finrank K W.range :=
    (rank_comp_le_right (D₁.comp (W.comp (D₂.comp f))) g).trans
      ((rank_comp_le_right (W.comp (D₂.comp f)) D₁).trans (rank_comp_le_left (D₂.comp f) W))
  have hWrank:=Submodule.finrank_mono hW
  have hh:=range_sub_finrank_le (g.comp (D₂.comp (W.comp (D₁.comp f))))
    (g.comp (D₁.comp (W.comp (D₂.comp f))))
  omega

section Diagonal
variable {I : Type*} [Fintype I]

def coordinateDiagonal (a : I→K) : (I→K)→ₗ[K](I→K) where
  toFun x i := a i*x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [smul_eq_mul,mul_left_comm]

noncomputable def coordinateZeroProjection (a : I→K) : (I→K)→ₗ[K](I→K) := by
  classical
  exact {
    toFun := fun x i=>if a i=0 then x i else 0
    map_add' := by intro x y; funext i; split_ifs <;> simp_all
    map_smul' := by intro c x; funext i; split_ifs <;> simp_all }

theorem coordinateZeroProjection_PD (a x : I→K) :
    coordinateZeroProjection a (coordinateDiagonal a x)=0 := by
  classical
  funext i
  change (if a i=0 then a i*x i else 0)=0
  split_ifs <;> simp_all

theorem coordinateZeroProjection_fix (a : I→K) (x : I→K) (hx:x∈(coordinateDiagonal a).ker) :
    coordinateZeroProjection a x=x := by
  classical
  funext i
  have he:=congrFun (LinearMap.mem_ker.mp hx) i
  change a i*x i=0 at he
  change (if a i=0 then x i else 0)=x i
  split_ifs with h
  · rfl
  · exact ((mul_eq_zero.mp he).resolve_left h).symm

theorem coordinateZeroProjection_ker (a : I→K) :
    (coordinateZeroProjection a).ker=(coordinateDiagonal a).range := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨fun i=>(a i)⁻¹*x i,?_⟩
    funext i
    have he:=congrFun (LinearMap.mem_ker.mp hx) i
    change (if a i=0 then x i else 0)=0 at he
    change a i*((a i)⁻¹*x i)=x i
    by_cases h:a i=0
    · simp [h] at he ⊢
      exact he.symm
    · rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
  · rintro ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (coordinateZeroProjection_PD a v)

theorem coordinateDiagonal_comm (a b : I→K) :
    (coordinateDiagonal a).comp (coordinateDiagonal b)=(coordinateDiagonal b).comp (coordinateDiagonal a) := by
  apply LinearMap.ext
  intro x
  funext i
  change a i*(b i*x i)=b i*(a i*x i)
  ring

end Diagonal

#print axioms compressed_defect_rank_bound
#print axioms compressed_commutator_rank_bound
#print axioms coordinateZeroProjection_ker
end M3Native
