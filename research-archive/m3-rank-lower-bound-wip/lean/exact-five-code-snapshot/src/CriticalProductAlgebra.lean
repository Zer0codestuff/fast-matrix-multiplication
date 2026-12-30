import CriticalFlag
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Algebra.Operations

/-! Dimension bounds for coordinatewise products of a power chain and
an invariant diagonal subspace.  Unordered basis products avoid any
division by 2 in the ground field. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

set_option backward.isDefEq.respectTransparency false in
theorem square_finrank_le_choose (D : Submodule K (I→K)) :
    Module.finrank K (D*D) ≤ (Module.finrank K D+1).choose 2 := by
  classical
  let b := Module.finBasis K D
  let v : Fin (Module.finrank K D)→(I→K) := fun j=>(b j).val
  have hspan : Submodule.span K (Set.range v)=D := by
    change Submodule.span K (Set.range (D.subtype ∘ b))=D
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  let w : Sym2 (Fin (Module.finrank K D))→(I→K) :=
    Sym2.lift ⟨fun i j=>v i*v j,fun i j=>mul_comm _ _⟩
  have hle : D*D≤Submodule.span K (Set.range w) := by
    rw [show D*D=(Submodule.span K (Set.range v))*(Submodule.span K (Set.range v)) from congrArg (fun E:Submodule K (I→K)=>E*E) hspan.symm,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,c,hc,rfl⟩
    obtain ⟨i,rfl⟩:=ha
    obtain ⟨j,rfl⟩:=hc
    exact Submodule.subset_span ⟨s(i,j),by simp [w]⟩
  exact (Submodule.finrank_mono hle).trans (by
    have hh := finrank_range_le_card (R:=K) w
    change Module.finrank K (Submodule.span K (Set.range w))≤Fintype.card (Sym2 (Fin (Module.finrank K D))) at hh
    simpa [Sym2.card] using hh)

set_option backward.isDefEq.respectTransparency false in
theorem powerSpan_finrank_le (x f : I→K) (d : ℕ) :
    Module.finrank K (powerSpan x f d)≤d := by
  have hh:=finrank_range_le_card (R:=K) (fun j:Fin d=>x^(j:ℕ)*f)
  change Module.finrank K (powerSpan x f d)≤Fintype.card (Fin d) at hh
  rwa [Fintype.card_fin] at hh

theorem powerSpan_mul_le (x f g : I→K) (a b : ℕ) :
    powerSpan x f a*powerSpan x g b≤powerSpan x (f*g) (a+b-1) := by
  unfold powerSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro z ⟨u,hu,v,hv,rfl⟩
  obtain ⟨i,rfl⟩:=hu
  obtain ⟨j,rfl⟩:=hv
  apply Submodule.subset_span
  refine ⟨⟨i.val+j.val,by omega⟩,?_⟩
  change x^(i.val+j.val)*(f*g)=(x^i.val*f)*(x^j.val*g)
  rw [pow_add]
  ac_rfl

theorem invariant_pow_mem (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) (v : I→K) (hv:v∈G) (j:ℕ) :
    x^j*v∈G := by
  induction j with
  | zero => simpa using hv
  | succ j ih => simpa [pow_succ',mul_assoc] using hx _ ih

theorem powerSpan_mul_invariant_le (G : Submodule K (I→K)) (x f : I→K)
    (hx : ∀ v∈G,x*v∈G) (d : ℕ) :
    powerSpan x f d*G≤G.map (diagMul f) := by
  apply Submodule.mul_le.mpr
  intro u hu v hv
  have hh : powerSpan x f d≤(G.map (diagMul f)).comap (diagMul v) := by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    change v*(x^j.val*f)∈G.map (diagMul f)
    refine ⟨x^j.val*v,invariant_pow_mem G x hx v hv j.val,?_⟩
    change f*(x^j.val*v)=v*(x^j.val*f)
    ac_rfl
  have he := hh hu
  change v*u∈G.map (diagMul f) at he
  simpa [mul_comm] using he

theorem map_diagonal_finrank_le (D : Submodule K (I→K)) (f : I→K) :
    Module.finrank K (D.map (diagMul f))≤Module.finrank K D := by
  let L : D→ₗ[K](I→K) := (diagMul f).comp D.subtype
  have he : L.range=D.map (diagMul f) := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  rw [← he]
  have hh := LinearMap.finrank_range_add_finrank_ker L
  omega

theorem flag_square_bound
    {S R : Submodule K (I→K)} {x : I→K} (F : GrowthFlag S R x) :
    Module.finrank K (R*R)≤2*F.d+1+Module.finrank K F.G+
      Module.finrank K (F.G*F.G) := by
  let C := powerSpan x F.seed (F.d+1)
  let A := powerSpan x (F.seed*F.seed) (2*F.d+1)
  let B := F.G.map (diagMul F.seed)
  have hc : C*C≤A := by
    have hh:=powerSpan_mul_le x F.seed F.seed (F.d+1) (F.d+1)
    have he : F.d+1+(F.d+1)-1=2*F.d+1 := by omega
    simpa [A,C,he] using hh
  have hb : C*F.G≤B := powerSpan_mul_invariant_le F.G x F.seed F.invariant (F.d+1)
  have he : R=F.G⊔C := F.span_R
  have hle : R*R≤(A⊔B)⊔(F.G*F.G) := by
    rw [show R*R=(F.G⊔C)*(F.G⊔C) from congrArg (fun E:Submodule K (I→K)=>E*E) he,Submodule.sup_mul,Submodule.mul_sup,Submodule.mul_sup,Submodule.mul_comm F.G C]
    exact sup_le (sup_le le_sup_right (hb.trans (le_sup_right.trans le_sup_left)))
      (sup_le (hb.trans (le_sup_right.trans le_sup_left)) (hc.trans (le_sup_left.trans le_sup_left)))
  have hb' := map_diagonal_finrank_le F.G F.seed
  have ha := powerSpan_finrank_le x (F.seed*F.seed) (2*F.d+1)
  have hd := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_add_le_finrank_add_finrank (A⊔B) (F.G*F.G)
  have hsup' := Submodule.finrank_add_le_finrank_add_finrank A B
  change Module.finrank K A≤_ at ha
  change Module.finrank K B≤_ at hb'
  omega

#print axioms square_finrank_le_choose
#print axioms powerSpan_mul_le
#print axioms powerSpan_mul_invariant_le
#print axioms flag_square_bound
end M3CriticalFive
