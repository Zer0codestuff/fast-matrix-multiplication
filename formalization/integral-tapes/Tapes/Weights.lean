module
public import Tapes.Shadows

/-! Diagonal changes preserving the multiplication tensor and the dimensions of the relations. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
variable {n d : ℕ}

structure Weight (n : ℕ) where
  u : ℤ
  v : ℤ
  z : Fin n → ℤ

namespace Weight
variable (w : Weight n) (δ : K) (P : Batch K n)
def flip : Weight n := ⟨w.v,w.u,fun h => -w.z h⟩
def first (x : Ax) := x.1.val * w.u + x.2.val * w.v
def second (i : Lane n) := w.z i.2 - i.1.val * w.u
def third (i : Lane n) := -w.z i.2 - i.1.val * w.v
def key (g : Grid n d) := w.z g.1 + g.2.1.val * w.u + g.2.2.val * w.v
def offset (d : ℕ) := w.v - w.u - d*(w.u+w.v)

def change : Batch K n where
  a x t := δ ^ w.first x * P.a x t
  b := Matrix.of fun i t => δ ^ w.second i * P.b i t
  c := Matrix.of fun j t => δ ^ w.third j * P.c j t

theorem flip_change : (w.change δ P).flip = w.flip.change δ P.flip := by
  simp only [Batch.flip,change,flip,first,second,third,Prod.fst_swap,Prod.snd_swap,neg_neg]
  simp only [add_comm]

theorem total (hd : δ ≠ 0) (x : Ax) (i j : Lane n) :
    (w.change δ P).total x i j =
      δ ^ (w.first x + w.second i + w.third j) * P.total x i j := by
  rw [Batch.total_apply,Batch.total_apply,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [change,Matrix.of_apply,zpow_add₀ hd]
  ac_rfl

theorem undo (hd : δ ≠ 0) : w.change δ⁻¹ (w.change δ P) = P := by
  have e (i : ℤ) (x : K) : δ⁻¹ ^ i * (δ ^ i * x) = x := by
    rw [inv_zpow,inv_mul_cancel_left₀ (zpow_ne_zero i hd)]
  simp only [change,Matrix.of_apply,e]
  rfl

def score : {d : ℕ} → Word (Lane n) d → ℤ
  | 0,t => w.first t.2.1 + w.first t.2.2.1 + w.second t.2.2.2
  | k+1,t => -w.first (t.1 0) + score (d:=k) (Fin.tail t.1,t.2)

def action (d : ℕ) : Raw K (Lane n) d →ₗ[K] Raw K (Lane n) d where
  toFun r t := δ ^ w.score t * r t
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem action_pin (t : Word (Lane n) d) :
    w.action δ d (pin t) = δ ^ w.score t • pin t := by
  ext i
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,pin_at,Pi.smul_apply,smul_eq_mul]
  split <;> simp_all only [mul_zero]

theorem action_atom (a b : Ax) (i : Lane n) :
    w.action δ 0 (atom a b i) =
      δ ^ (w.first a + w.first b + w.second i) • atom a b i :=
  w.action_pin δ (headWord a b i)

theorem action_tick (hd : δ ≠ 0) (x : Ax) (r : Raw K (Lane n) d) :
    w.action δ (d+1) (tick x r) = δ ^ (-w.first x) • tick x (w.action δ d r) := by
  have e : (w.action δ (d+1)).comp (tick x) =
      δ ^ (-w.first x) • (tick x).comp (w.action δ d) := by
    apply send_ext
    intro t
    rw [LinearMap.comp_apply,tick_pin,action_pin,LinearMap.smul_apply,LinearMap.comp_apply,
      action_pin,map_smul,tick_pin,smul_smul,← zpow_add₀ hd]
    simp only [cons,score,Fin.cons_zero,Fin.tail_cons]
  exact LinearMap.congr_fun e r

theorem action_row (hd : δ ≠ 0) (b : Ax) (t : Terms n) :
    w.action δ 0 (rowRel P.cols b t) = δ ^ w.first b • rowRel (w.change δ P).cols b t := by
  simp only [rowRel,map_sum,map_smul,action_atom,Finset.smul_sum,Batch.cols,change,Matrix.of_apply,
    smul_smul,zpow_add₀ hd]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  congr 1
  ac_rfl

theorem preserves_rel (hd : δ ≠ 0) {G H : Slices K (Lane n) J}
    (he : ∀ b j, Rel H (w.action δ 0 (rowRel G b j))) {r : Raw K (Lane n) d} (hr : Rel G r) :
    Rel H (w.action δ d r) := by
  induction hr with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h₁ h₂ => rw [map_add]; exact .add h₁ h₂
  | smul a _ h => rw [map_smul]; exact .smul _ h
  | alt a i => rw [action_atom]; exact .smul _ (.alt _ _)
  | skew a b i =>
    rw [map_add,action_atom,action_atom,add_comm (w.first b) (w.first a),← smul_add]
    exact .smul _ (.skew _ _ _)
  | row b t => exact he b t
  | point b i =>
    have e (a : Ax) : w.action δ 1 (tick a (atom a b i)) =
        δ ^ (w.first b + w.second i) • tick a (atom a b i) := by
      rw [action_tick w δ hd,action_atom,map_smul,smul_smul,← zpow_add₀ hd,add_assoc,
        neg_add_cancel_left]
    rw [map_sum]
    simp only [e,← Finset.smul_sum]
    exact .smul _ (.point _ _)
  | grow x _ ih => rw [action_tick w δ hd]; exact .smul _ (.grow _ ih)
  | swap x y v =>
    simp only [map_sub,action_tick w δ hd,map_smul,smul_smul]
    rw [mul_comm (δ ^ (-w.first y)) (δ ^ (-w.first x)),← smul_sub]
    exact .smul _ (.swap _ _ _)

theorem preserves (hd : δ ≠ 0) {r : Raw K (Lane n) d} (hr : Rel P.cols r) :
    Rel (w.change δ P).cols (w.action δ d r) := by
  apply w.preserves_rel δ hd _ hr
  intro b t
  rw [action_row w δ P hd]
  exact .smul _ (.row _ _)

theorem preserves_total (hd : δ ≠ 0) {r : Raw K (Lane n) d} (hr : Rel P.total r) :
    Rel (w.change δ P).total (w.action δ d r) := by
  apply w.preserves_rel δ hd _ hr
  intro b j
  have he : w.action δ 0 (rowRel P.total b j) =
      δ ^ (w.first b - w.third j) • rowRel (w.change δ P).total b j := by
    simp only [rowRel,map_sum,map_smul,action_atom,Finset.smul_sum,w.total δ P hd,smul_smul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← zpow_add₀ hd,mul_comm (P.total a i j)]
    rw [show w.first b - w.third j + (w.first a + w.second i + w.third j) =
      w.first a + w.first b + w.second i by ring]
  rw [he]
  exact .smul _ (.row _ _)

theorem piece_eq (hd : δ ≠ 0) (d : ℕ) :
    finrank K (Piece (w.change δ P).cols d) = finrank K (Piece P.cols d) := by
  have e (z : K) (hz : z ≠ 0) (Q : Batch K n) :
      finrank K (rels Q.cols d) ≤ finrank K (rels (w.change z Q).cols d) := by
    let f := (w.action z d).restrict (p:=rels Q.cols d) (q:=rels (w.change z Q).cols d)
      (fun _ hv => w.preserves z Q hz hv)
    apply LinearMap.finrank_le_finrank_of_injective (f:=f)
    intro x y he
    apply Subtype.ext
    ext t
    exact mul_left_cancel₀ (zpow_ne_zero (w.score t) hz) (congrFun (congrArg Subtype.val he) t)
  have he := e δ⁻¹ (inv_ne_zero hd) (w.change δ P)
  rw [w.undo δ P hd] at he
  unfold Piece
  rw [Submodule.finrank_quotient,Submodule.finrank_quotient,le_antisymm he (e δ hd P)]

theorem action_root (h : Fin n) (i : ℕ) (hi : i ≤ 3) :
    w.action δ 0 (Cube.root K h i) =
      δ ^ (w.z h + i*w.u + w.offset 0) • Cube.root K h i := by
  rw [Cube.root,Cube.stone,map_smul,action_atom,smul_comm]
  have E : w.first ((Cube.trip i).2.1,0) + w.first ((Cube.trip i).2.2,1) +
      w.second (rev (Cube.trip i).1,h) = w.z h + i*w.u + w.offset 0 := by
    interval_cases i <;> norm_num [first,second,offset,Cube.trip,rev] <;> ring
  rw [E]

theorem action_tree (hd : δ ≠ 0) (h : Fin n) (i j : ℕ) (hi : i ≤ d+3) (hj : j ≤ d) :
    w.action δ d (tree K h d i j) =
      δ ^ (w.z h + i*w.u + j*w.v + w.offset d) • tree K h d i j := by
  induction d generalizing i j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [tree,w.action_root δ h i hi]
    simp
  | succ d ih =>
    rw [tree,jump,LinearMap.smul_apply,map_smul,w.action_tick δ hd,ih _ _ (by omega) (by omega),
      map_smul,smul_smul (δ ^ _),← zpow_add₀ hd,smul_comm]
    have h1 (t : ℕ) : ((rev (digit t)).val : ℤ) = 1 - t + ((t-1:ℕ):ℤ) := by
      rw [rev_val]
      have := digit_add t
      have := bit_le (digit t)
      omega
    simp only [first,turn,h1,offset,Nat.cast_add,Nat.cast_one]
    congr 2
    ring

theorem action_rep (hd : δ ≠ 0) (g : Grid n d) :
    w.action δ d (rep K g) = δ ^ (w.key g + w.offset d) • rep K g :=
  w.action_tree δ hd _ _ _ (Nat.le_of_lt_succ g.2.1.isLt) (Nat.le_of_lt_succ g.2.2.isLt)

end Weight
end Tapes.Rect
