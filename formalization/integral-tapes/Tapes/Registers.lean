module
public import Tapes.Coordinates

/-! Embed the four independent register types in a common coordinate space and test all covectors. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

variable {X Y Z W U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

def coeff (e : X ↪ U) (a : Form K (U → K)) (x : X) := a (Pi.single (e x) 1)
def includeTag (e : X ↪ U) (x : X → K) : U → K :=
  ∑ r, x r • Pi.single (e r) 1

theorem includeTag_apply (e : X ↪ U) (x : X → K) (s : X) :
    includeTag e x (e s) = x s := by
  simp [includeTag,Finset.sum_apply,Pi.single_apply,e.injective.eq_iff]

def register (e : X ↪ U) (x : T → X → K) (A : Chart K X) : Site K (U → K) T where
  tag t := includeTag e (x t)
  op := LinearMap.mk₂ K (fun v a i => ∑ y, coeff e a y • ∑ r, v (e r) • A r y i)
    (by intros; ext; simp [add_smul,sum_add_distrib,smul_add])
    (by
      intro c v a
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,smul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _)
    (by intros; ext; simp [coeff,add_smul,sum_add_distrib])
    (by
      intro c v a
      funext i
      simp only [coeff,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul,mul_assoc])

theorem register_run (e : X ↪ U) (x : T → X → K) (A : Chart K X) (t : T)
    (a : Form K (U → K)) (i : Bit) :
    (register e x A).run t a i = ∑ y, coeff e a y • act A x t y i := by
  change (∑ y, coeff e a y • ∑ r, includeTag e (x t) (e r) • A r y i) = _
  simp only [includeTag_apply,act]

theorem register_read (e : X ↪ U) (x : T → X → K) (A : Chart K X) (t : T)
    (a : Form K (U → K)) :
    a ((register e x A).tag t) = ∑ r, coeff e a r * x t r := by
  change a (includeTag e (x t)) = _
  simp only [includeTag,map_sum,map_smul,smul_eq_mul,coeff,mul_comm]

theorem four_expand (x a : X → K) (y b : Y → K) (z c : Z → K) (p d : W → K) :
    (∑ r, x r * a r) * (∑ r, y r * b r) * (∑ r, z r * c r) * (∑ r, p r * d r) =
    ∑ i, ∑ j, ∑ k, ∑ l, (x i * y j * z k * p l) * (a i * b j * c k * d l) := by
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum _ _ (x i * a i),Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl; intro j _
  rw [Finset.mul_sum _ _ (x i * a i * (y j * b j)),Finset.sum_mul]
  apply sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun l _ => by ring

variable [Fintype T]
theorem register_tally (e : X ↪ U) (g : Y ↪ U) (m : Z ↪ U) (n : W ↪ U)
    {F : X → Y → Z → W → K} {x : T → X → K} {y : T → Y → K} {z : T → Z → K} {p : T → W → K}
    (h : ∀ a b c d, F a b c d = ∑ t, x t a * y t b * z t c * p t d)
    (A : Chart K X) (B : Chart K Y) (C : Chart K Z) (D : Chart K W)
    (a b c d : Form K (U → K)) :
    tally (register e x A) (register g y B) (register m z C) (register n p D) a b c d =
      ∑ i, ∑ j, ∑ k, ∑ l, coeff e a i * coeff g b j * coeff m c k * coeff n d l * F i j k l := by
  simp only [tally,register_read,four_expand]
  rw [swapFour]
  simp only [h,Finset.mul_sum]

theorem toSites (e : X ↪ U) (g : Y ↪ U) (m : Z ↪ U) (n : W ↪ U)
    {F : X → Y → Z → W → K} {x : T → X → K} {y : T → Y → K} {z : T → Z → K} {p : T → W → K}
    (h : ∀ a b c d, F a b c d = ∑ t, x t a * y t b * z t c * p t d)
    {A : Chart K X} {B : Chart K Y} {C : Chart K Z} {D : Chart K W}
    (hh : ∀ a b c d i j k l,
      ∑ r, ∑ s, ∑ u, ∑ v, F r s u v * loop (A r a i) (B s b j) (C u c k) (D v d l) =
        pulse i j k l (F a b c d)) (nz : Nonzero F) :
    Works (register e x A) (register g y B) (register m z C) (register n p D) ∧
    Live (register e x A) (register g y B) (register m z C) (register n p D) := by
  constructor
  · intro a b c d i j k l
    simp only [register_run,loop_expand]
    rw [swapFour,register_tally e g m n h]
    simp_rw [← Finset.mul_sum,regroup h,hh]
    unfold pulse
    split <;> simp
  obtain ⟨i,j,k,l,hne⟩ := nz
  refine ⟨LinearMap.proj (e i),LinearMap.proj (g j),LinearMap.proj (m k),LinearMap.proj (n l),?_⟩
  rw [h] at hne
  simpa only [tally,register,LinearMap.proj_apply,includeTag_apply] using hne

end Tapes.Cycle
