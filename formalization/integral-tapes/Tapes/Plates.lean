module
public import Tapes.Windows

/-! A marked grid point on each occupied band gives a multiple of the shared minor. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix Polynomial
variable {n d : ℕ} {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  {s : Finset (Fin n)} {R : Type} [CommRing R]

structure Pick (s : Finset (Fin n)) (S : Finset (Grid n d)) where
  g : ↥s → Grid n d
  band : ∀ l, (g l).1 = l.val
  mark : ∀ l, g l ∈ S

def anyPick (S : Finset (Grid n d)) : Pick (S.image Prod.fst) S := by
  have E (l : ↥(S.image Prod.fst)) : ∃ g ∈ S, g.1 = l.val := mem_image.mp l.property
  choose g h e using E
  exact ⟨g,e,h⟩

def plate (e : OrderOn s) (M : ↥s → PairMat R) : Matrix (Lane n) (Fin n) R :=
  Matrix.of fun i j => wing (e j).2.val ((M (e j).2).col (e j).1) i

theorem plate_det (e : OrderOn s) (M : ↥s → PairMat R) (T : PairMat R) :
    ((window R e)ᵀ * tile n T * plate e M).det = ∏ j, (T * M j).det := by
  have he : (window R e)ᵀ * tile n T * plate e M =
      (blockDiagonal fun j => T * M j).submatrix e e := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.submatrix_apply,blockDiagonal_apply]
    simp only [transpose_apply,window,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    change (tile n T *ᵥ wing (e j).2.val ((M (e j).2).col (e j).1)) (loc (e i)) = _
    rw [tile_wing]
    simp only [loc,wing,Subtype.val_inj]
    split
    · next eq => rw [eq]; rfl
    rfl
  rw [he,det_submatrix_equiv_self,det_blockDiagonal]

theorem window_drops (e : OrderOn s) :
    Drops O (window L e) (window (Red O) e) := by
  intro i j
  simp only [window,Matrix.of_apply]
  split <;> first | exact Falls.one | exact Falls.zero

def specializes (O : ValuationSubring L) (F : L[X]) (f : Red O → Red O) :=
  ∀ ⦃a b⦄, Falls O a b → Falls O (F.eval a) (f b)

def Pick.mass {S : Finset (Grid n d)} (p : Pick s S) (B : Chart K) (t : K) :=
  ∏ l, B.mass t d (p.g l).2.1 (p.g l).2.2

namespace Normal
variable (N : Normal O P A B)
def minor (e : OrderOn s) (D : Panel L n) :=
  (((window L[X] e)ᵀ * D.map C) * vary C Polynomial.X N.U N.W).det

theorem sections (e : OrderOn s) (h : Batch.Approaches O P)
    (p : Pick s (marks (shadow O P d))) :
    ∃ M : Matrix (Lane n) (Fin n) L[X],
      (∃ Q : Matrix (Fin n) (Fin n) L[X], M = vary C Polynomial.X N.U N.W * Q) ∧
      ∀ ⦃a b⦄, Falls O a b →
        Drops O (M.map (evalRingHom a)) (plate e fun l => duo B b (p.g l)) := by
  choose v hv he using fun l => marked_lift h (p.mark l)
  let M := Matrix.of fun i j => N.output C Polynomial.X (v (e j).2) (e j).1 i
  choose q hq using fun j => N.output_mem C Polynomial.X (hv (e j).2) (e j).1
  refine ⟨M,⟨Matrix.of fun i j => q j i,?_⟩,?_⟩
  · apply Matrix.ext; intro i j; exact (congrFun (hq j) i).symm
  intro a b hab i j
  have hj := N.output_drops C Polynomial.X (evalRingHom a) (fun u => eval_C) (s:=b) (by simpa using hab)
    (he (e j).2) (e j).1
  rw [p.band] at hj
  exact hj i

theorem multiple (e : OrderOn s) (h : Batch.Approaches O P)
    (p : Pick s (marks (shadow O P d))) {D : Panel L n} {T : PairMat (Red O)}
    (hd : Drops O D (tile n T)) (ht : T.det ≠ 0) :
    ∃ F : L[X], N.minor e D ∣ F ∧ specializes O F (p.mass B) := by
  obtain ⟨M,⟨Q,hq⟩,hm⟩ := N.sections e h p
  let G := (window L[X] e)ᵀ * D.map C
  let u := T.det ^ Fintype.card ↥s
  obtain ⟨c,hc⟩ := Falls.lift u⁻¹
  refine ⟨(G * M).det * C c, ⟨Q.det * C c,?_⟩,?_⟩
  · rw [hq,← Matrix.mul_assoc,det_mul,mul_assoc]; rfl
  intro a b he
  have hD : (D.map C).map (evalRingHom a) = D := by ext i j; simp
  have hp := Falls.det (((window_drops e).transpose.mul hd).mul (hm he))
  rw [eval_mul,eval_C]
  change Falls O (evalRingHom a (G * M).det * c) _
  rw [RingHom.map_det]
  change Falls O (((G * M).map (evalRingHom a)).det * c) _
  rw [Matrix.map_mul,show G = _ from rfl,Matrix.map_mul,transpose_map,window_map,hD]
  rw [plate_det] at hp
  simp only [det_mul,duo_det,prod_mul_distrib,prod_const,card_univ] at hp
  have hw := hp.mul hc
  change Falls O _ (u * p.mass B b * u⁻¹) at hw
  rw [mul_comm u,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one] at hw
  exact hw
end Normal
end Tapes.Rect
