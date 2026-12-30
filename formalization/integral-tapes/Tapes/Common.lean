module
public import Tapes.MirrorMinor

/-! The common divisor has full degree on the special fiber. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix Polynomial
variable {n d : ℕ} {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  {s : Finset (Fin n)} {S : Finset (Grid n d)}

def Chart.massPoly (G : Chart K) (g : Grid n d) : K[X] :=
  let f (i : Bit) := C (G.g i 1 ^ 2) - X * C (G.g i 0 ^ 2)
  let h (i : Bit) := C (G.h i 0 ^ 2) - X * C (G.h i 1 ^ 2)
  C (G.cubic * G.scalar ^ d) *
    (f 0 ^ (d+3-g.2.1.val) * f 1 ^ g.2.1.val) *
    (h 0 ^ (d-g.2.2.val) * h 1 ^ g.2.2.val)

theorem Chart.massPoly_eval (G : Chart K) (g : Grid n d) (t : K) :
    (G.massPoly g).eval t = G.mass t d g.2.1 g.2.2 := by
  simp only [massPoly,mass,powers,fstForm,sndForm,eval_mul,eval_C,eval_pow,eval_sub,eval_X]

def Pick.poly (p : Pick s S) (B : Chart K) := ∏ l, B.massPoly (p.g l)

theorem Pick.poly_eval (p : Pick s S) (G : Chart K) (t : K) :
    (p.poly G).eval t = p.mass G t := by
  change evalRingHom t _ = _
  rw [Pick.poly,map_prod]
  simp only [coe_evalRingHom,Chart.massPoly_eval,Pick.mass]

theorem Pick.origin (p : Pick s S) (h : ∀ i j, B.mass 0 d i j ≠ 0) :
    (p.poly B).eval 0 ≠ 0 := by
  rw [Pick.poly_eval,Pick.mass]
  exact prod_ne_zero_iff.mpr fun _ _ => h _ _

theorem reflect_ne {f : K[X]} (hf : f ≠ 0) (n : ℕ) : reflect n f ≠ 0 := by
  intro he
  apply hf
  ext i
  have E := congrArg (fun q : K[X] => q.coeff (revAt n i)) he
  simpa only [coeff_reflect,revAt_invol,coeff_zero] using E

theorem preserves_origin {f g : K[X]} (hg : g.eval 0 ≠ 0) (hd : f ∣ g) : f.eval 0 ≠ 0 := by
  obtain ⟨q,rfl⟩ := hd
  rw [eval_mul] at hg
  exact left_ne_zero_of_mul hg

namespace Normal
variable (N : Normal O P A B)
theorem divisible (e : OrderOn s) (h : Batch.Approaches O P)
    (p : Pick s (marks (shadow O P d))) {D : Panel L n} {T : PairMat (Red O)}
    (hd : Drops O D (tile n T)) (ht : T.det ≠ 0) :
    ∃ F : L[X], N.minor e D ∣ F ∧ specializes O F (fun a => (p.poly B).eval a) := by
  simpa only [Pick.poly_eval] using N.multiple e h p hd ht

theorem minor_ne (e : OrderOn (bands O P)) (h : Batch.Approaches O P)
    (he : ∀ i j, B.mass 0 64 i j ≠ 0) : N.minor e 1 ≠ 0 := by
  let p := anyPick (marks (shadow O P 64))
  obtain ⟨F,hd,hf⟩ := N.divisible e h p (D:=1) (T:=1) (by rw [tile_one]; exact Drops.one)
    (by rw [det_one]; exact one_ne_zero)
  have hn := (hf Falls.zero).ne (p.origin he)
  intro hz
  rw [hz,zero_dvd_iff] at hd
  exact hn (by rw [hd,eval_zero])

end Normal

structure Common (O : ValuationSubring L) (P : Batch L n) (p : Roots (Red O))
    (f : (Red O)[X]) : Prop where
  ne : f ≠ 0
  degree : f.natDegree = n
  left : ∀ w : Pick (bands O P) (marks (shadow O P 64)), f ∣ w.poly p.chart
  right : ∀ w : Pick (bands O P.flip) (marks (shadow O P.flip 64)), f ∣ w.poly p.chart.right

theorem common [Infinite L] [Infinite (Red O)] {p : Roots (Red O)}
    (N : Normal O P A p.chart) (H : Fixed O P) (b : Balanced O P) :
    ∃ f, Common O P p f := by
  let e := orderOn b.left
  let r := orderOn b.right
  obtain ⟨c,f,hc,hf,h⟩ := primitive O (N.minor_ne e H.left.1 (p.mass_left _))
  refine ⟨f,hf,?_,?_,?_⟩
  · have le : f.natDegree ≤ n := by
      refine h.degree.trans ((natDegree_C_mul_le _ _).trans ?_)
      rw [N.left_minor]
      exact pencil_bound _ _
    let w := anyPick (marks (shadow O P 64))
    obtain ⟨F,hd,hF⟩ := N.reverse.divisible e H.left.1 w
      ((Chart.Reduces.exchange' (O:=O)).tile n) (by simp [exchange,det_fin_two])
    have hr := h.reflect n
    rw [reflect_C_mul,← N.reverse_minor] at hr
    have hn := preserves_origin (w.origin (p.mass_rev _))
      (hr.scalar_dvd hc (reflect_ne hf n) hd hF)
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero] at hn
    exact le_antisymm le (le_natDegree_of_ne_zero hn)
  · intro w
    obtain ⟨F,hd,hF⟩ := N.divisible e H.left.1 w (D:=1) (T:=1)
      (by rw [tile_one]; exact Drops.one) (by simp)
    exact h.scalar_dvd hc hf hd hF
  intro w
  have ht := N.inverse.2.2.transpose.mul ((Chart.Reduces.exchange' (O:=O)).tile n)
  rw [tile_transpose,tile_mul] at ht
  obtain ⟨F,hd,hF⟩ := N.opposite.divisible r H.right.1 w ht
    (by rw [det_mul,det_transpose]; simp [hyper,exchange,det_fin_two])
  exact h.scalar_dvd hc hf ((N.right_minor e r b.disjoint).trans hd) hF

end Tapes.Rect
