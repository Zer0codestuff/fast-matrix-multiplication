import PhysicalBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
/-! Nonzero coordinate-product dimension bound by elementary induction,
as used for the second conductor. -/
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

def coordinateKernel (X : Submodule K (I → K)) (i : I) :
    Submodule K (I → K) := X ⊓ (LinearMap.proj i).ker

theorem coordinateKernel_le (X : Submodule K (I → K)) (i : I) :
    coordinateKernel X i ≤ X := inf_le_left

theorem coordinateKernel_finrank (X : Submodule K (I → K)) (i : I)
    (x : I → K) (hx : x ∈ X) (hxi : x i ≠ 0) :
    Module.finrank K X = Module.finrank K (coordinateKernel X i) + 1 := by
  have hnot : x ∉ coordinateKernel X i := fun h => hxi h.2
  have he : coordinateKernel X i ⊔ K ∙ x = X := by
    apply le_antisymm
    · exact sup_le (coordinateKernel_le X i) ((Submodule.span_singleton_le_iff_mem x X).2 hx)
    · intro v hv
      let a := v i / x i
      let w := v - a • x
      have hwX : w ∈ X := X.sub_mem hv (X.smul_mem a hx)
      have hw0 : w i = 0 := by
        change v i - (v i / x i) * x i = 0
        field_simp [hxi] <;> simp
      have hw : w ∈ coordinateKernel X i := ⟨hwX,hw0⟩
      exact Submodule.mem_sup.mpr ⟨w,hw,a • x,
        Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,by simp [w]⟩
  calc
    Module.finrank K X = Module.finrank K (↑(coordinateKernel X i ⊔ K ∙ x) : Type _) := congrArg (fun s : Submodule K (I → K) => Module.finrank K s) he.symm
    _ = _ := Submodule.finrank_sup_span_singleton hnot

theorem productSpan_mono_left {X X' Y : Submodule K (I → K)}
    (h : X ≤ X') : productSpan X Y ≤ productSpan X' Y := by
  apply Submodule.span_le.mpr
  rintro w ⟨x,hx,y,hy,rfl⟩
  exact mul_mem_productSpan (h hx) hy

theorem productSpan_coordinateKernel_lt
    (X Y : Submodule K (I → K)) (i : I)
    (x y : I → K) (hx : x ∈ X) (hy : y ∈ Y)
    (hxy : (x*y) i ≠ 0) :
    productSpan (coordinateKernel X i) Y < productSpan X Y := by
  have hle := productSpan_mono_left (Y := Y) (coordinateKernel_le X i)
  apply lt_of_le_of_ne hle
  have hz : productSpan (coordinateKernel X i) Y ≤
      (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨a,ha,b,hb,rfl⟩
    have ha0 : a i = 0 := ha.2
    change a i * b i = 0
    rw [ha0,zero_mul]
  intro he
  have hm := hz (he.symm ▸ mul_mem_productSpan hx hy)
  exact hxy hm

/-- One fixed nonzero word gives an injective multiplication on the
opposite space under the zero-free product hypothesis. -/
theorem productSpan_finrank_right_le
    (X Y : Submodule K (I → K)) (x : I → K) (hx : x ∈ X) (hx0 : x ≠ 0)
    (hnz : ∀ a ∈ X, ∀ b ∈ Y, a ≠ 0 → b ≠ 0 → a*b ≠ 0) :
    Module.finrank K Y ≤ Module.finrank K (productSpan X Y) := by
  let f := (diagMul x).domRestrict Y
  have hf : ∀ y, f y ∈ productSpan X Y :=
    fun y => mul_mem_productSpan hx y.property
  let g := f.codRestrict (productSpan X Y) hf
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    have hd : (a.val - b.val) ≠ 0 := sub_ne_zero.mpr hn
    have hmul : x*(a.val-b.val) = 0 := by
      have hh : x*a.val = x*b.val := congrArg Subtype.val he
      rw [mul_sub,hh,sub_self]
    exact hnz x hx (a.val-b.val) (Y.sub_mem a.property b.property) hx0 hd hmul
  exact LinearMap.finrank_le_finrank_of_injective hg

/-- Hopf's dimension bound for a coordinate product with no zero products
between nonzero vectors of the two given spaces. -/
theorem productSpan_finrank_hopf
    (X Y : Submodule K (I → K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (hnz : ∀ a ∈ X, ∀ b ∈ Y, a ≠ 0 → b ≠ 0 → a*b ≠ 0) :
    Module.finrank K X + Module.finrank K Y ≤
      Module.finrank K (productSpan X Y) + 1 := by
  classical
  have aux : ∀ n : ℕ, ∀ X' : Submodule K (I → K),
      Module.finrank K X' = n → X' ≠ ⊥ →
      (∀ a ∈ X', ∀ b ∈ Y, a ≠ 0 → b ≠ 0 → a*b ≠ 0) →
      Module.finrank K X' + Module.finrank K Y ≤
        Module.finrank K (productSpan X' Y) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X' hdim hX' hz
      obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hX'
      obtain ⟨y,hy,hy0⟩ := (Submodule.ne_bot_iff _).mp hY
      obtain ⟨i,hi⟩ := M3Pointcap.exists_nonzero_coord (hz x hx y hy hx0 hy0)
      have hxi : x i ≠ 0 := fun h => hi (by simp [Pi.mul_apply,h])
      let X0 := coordinateKernel X' i
      have hd := coordinateKernel_finrank X' i x hx hxi
      by_cases hX0 : X0 = ⊥
      · have h0 : Module.finrank K X0 = 0 := Submodule.finrank_eq_zero.mpr hX0
        have hb := productSpan_finrank_right_le X' Y x hx hx0 hz
        change Module.finrank K X' = Module.finrank K X0 + 1 at hd
        omega
      · have hlt : Module.finrank K X0 < n := by
          change Module.finrank K X' = Module.finrank K X0 + 1 at hd
          omega
        have h0 := ih _ hlt X0 rfl hX0
          (fun a ha b hb ha0 hb0 => hz a (coordinateKernel_le X' i ha) b hb ha0 hb0)
        have h1 := Submodule.finrank_lt_finrank_of_lt
          (productSpan_coordinateKernel_lt X' Y i x y hx hy hi)
        change Module.finrank K X' = Module.finrank K X0 + 1 at hd
        change Module.finrank K (productSpan X0 Y) <
          Module.finrank K (productSpan X' Y) at h1
        omega
  exact aux _ X rfl hX hnz

#print axioms coordinateKernel_finrank
#print axioms productSpan_coordinateKernel_lt
#print axioms productSpan_finrank_right_le
#print axioms productSpan_finrank_hopf
end M3Conductor
