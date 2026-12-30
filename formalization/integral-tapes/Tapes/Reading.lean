module
public import Tapes.Evaluation

/-! Evaluation of words in a matrix pencil over a coefficient ring. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {R : Type} [CommRing R] {d : ℕ} [Fintype I] [DecidableEq I]

structure Reader (R I : Type) [CommRing R] where
  G : Chart R
  t : R
  P : Test R I
  S : Matrix I I R

namespace Reader
variable (D : Reader R I) (f : K →+* R)
def glyph : {d : ℕ} → Word I d → I → R
  | 0,w => D.P.wedge (D.G.forms D.t w.2.1) (D.G.forms D.t w.2.2.1) *ᵥ D.S.col w.2.2.2
  | k+1,w => D.P.tail D.G D.t (w.1 0) *ᵥ glyph (d:=k) (Fin.tail w.1,w.2)

def run (d : ℕ) : Raw K I d →ₛₗ[f] (I → R) where
  toFun v := ∑ w, f (v w) • D.glyph w
  map_add' v u := by simp only [Pi.add_apply,map_add,add_smul,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum,smul_smul]

theorem run_pin (w : Word I d) : D.run f d (pin w) = D.glyph w := by
  change (∑ j, f ((pin w : Raw K I d) j) • D.glyph j) = _
  simp [pin_at,apply_ite f,ite_smul]
theorem run_atom (a b : Ax) (i : I) :
    D.run f 0 (atom a b i) =
    D.P.wedge (D.G.forms D.t a) (D.G.forms D.t b) *ᵥ D.S.col i :=
  D.run_pin f (headWord a b i)
theorem run_tick (x : Ax) (v : Raw K I d) :
    D.run f (d+1) (tick x v) = D.P.tail D.G D.t x *ᵥ D.run f d v := by
  rw [← rebuild v]
  simp only [map_sum,map_smul,map_smulₛₗ,tick_pin,run_pin,mulVec_sum,mulVec_smul]
  apply sum_congr rfl
  intro w _
  simp only [cons,glyph,Fin.cons_zero,Fin.tail_cons]

theorem run_point (b : Ax) (i : I) : D.run f 1 (∑ a, tick a (atom a b i)) = 0 := by
  simp only [map_sum,run_tick,run_atom,mulVec_mulVec,← Matrix.sum_mulVec,D.P.point,zero_mulVec]

theorem respects (C : Slices K I J) (V : Submodule R (I → R))
    (h : ∀ v ∈ V, D.P.M *ᵥ v ∈ V)
    (e : ∀ b j, D.run f 0 (rowRel C b j) ∈ V)
    {v : Raw K I d} (hv : Rel C v) : D.run f d v ∈ V := by
  induction hv with
  | zero => rw [map_zero]; exact V.zero_mem
  | add _ _ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
  | smul a _ ih => rw [map_smulₛₗ]; exact V.smul_mem _ ih
  | alt a i => rw [run_atom,D.P.alt,zero_mulVec]; exact V.zero_mem
  | skew a b i =>
    rw [map_add,run_atom,run_atom,D.P.skew,neg_mulVec,neg_add_cancel]
    exact V.zero_mem
  | row b j => exact e b j
  | point b i => rw [run_point]; exact V.zero_mem
  | grow x hv ih =>
    rw [run_tick,Test.tail,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    exact V.add_mem (V.smul_mem _ ih) (V.smul_mem _ (h _ ih))
  | swap x y v =>
    simp only [map_sub,run_tick,mulVec_mulVec,D.P.tail_comm D.G D.t x y,sub_self]
    exact V.zero_mem

omit [DecidableEq I] in
theorem col_sum (M : Matrix I I R) (u : I → R) :
    (∑ i, u i • M.col i) = M *ᵥ u := by
  ext j
  simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]

theorem run_row (C : Slices K I J) (b : Ax) (j : J) :
    D.run f 0 (rowRel C b j) =
      ∑ a, D.P.wedge (D.G.forms D.t a) (D.G.forms D.t b) *ᵥ
        (D.S *ᵥ ((C a).map f).col j) := by
  rw [rowRel,map_sum]
  apply sum_congr rfl
  intro a _
  rw [← col_sum D.S]
  simp only [map_sum,map_smulₛₗ,run_atom,mulVec_sum,mulVec_smul,col_apply,Matrix.map_apply]

theorem kill (C : Slices K I I) (T : Matrix I I R) (H : Matrix I I R) (e : T * H = 1)
    (h : ∀ b, (∑ a, D.P.wedge (D.G.forms D.t a) (D.G.forms D.t b)
      * (D.S * (C a).map f * T)) = 0)
    {v : Raw K I d} (hv : Rel C v) : D.run f d v = 0 := by
  refine D.respects f C ⊥ ?_ ?_ hv
  · intro w hw
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw,mulVec_zero]
  intro b j
  rw [Submodule.mem_bot,run_row]
  have F := congrArg (fun M => (M * H : Matrix I I R).col j) (h b)
  simp only [Matrix.sum_mul,Matrix.mul_assoc,e,Matrix.mul_one,Matrix.zero_mul] at F
  have E (M N : Matrix I I R) : M *ᵥ N.col j = (M*N).col j := rfl
  simp only [E]
  ext i
  have h' := congrFun F i
  simpa only [Finset.sum_apply,col_apply,Matrix.sum_apply,Matrix.zero_apply,Pi.zero_apply] using h'

end Reader
end Tapes.Rect
