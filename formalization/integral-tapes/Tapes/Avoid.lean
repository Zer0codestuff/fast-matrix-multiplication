module
public import Tapes.Endpoints

/-! Lifting a change of basis while avoiding exceptional hyperplanes of the summands. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n : ℕ}

theorem avoid [Infinite (Red O)] [Fintype I] {x : L} (hn : x ≠ 0) (hx : Falls O x 0)
    (a b : I → L) (ha : ∀ i, a i ≠ 0) :
    ∃ c : L, Falls O c 1 ∧ ∀ i, c * a i + b i ≠ 0 := by
  choose v hv using (Falls.lift (O:=O))
  let f (z : Red O) := 1 + x * v z
  have inj : Function.Injective f := by
    intro z w e
    have H := mul_left_cancel₀ hn (add_left_cancel e : x * v z = x * v w)
    exact (hv z).unique (H.symm ▸ hv w)
  obtain ⟨_,⟨z,rfl⟩,h⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset
    (univ.image fun i => -b i / a i)
  refine ⟨f z,?_,fun i hi => h (mem_image.mpr ⟨i,mem_univ _,?_⟩)⟩
  · simpa only [zero_mul,add_zero] using Falls.one.add (hx.mul (hv z))
  exact ((eq_div_iff (ha i)).mpr (eq_neg_of_add_eq_zero_left hi)).symm

def contract (g h : PairMat K) (x : Ax) := g x.1 0 * h x.2 0 + g x.1 1 * h x.2 1
def firstRow (c : K) (g : PairMat K) : PairMat K :=
  Matrix.of fun i j => if i = 0 then c * g i j else g i j
theorem firstRow_drops {c : L} (e : Falls O c 1) {g : PairMat L} {h : PairMat (Red O)}
    (d : Drops O g h) : Drops O (firstRow c g) h := by
  intro i j
  simp only [firstRow,Matrix.of_apply]
  split
  · simpa only [one_mul] using e.mul (d i j)
  exact d i j

theorem regular_rows [Infinite (Red O)] {P : Batch L n} (H : Fixed O P)
    {g h : PairMat L} (he : contract g h (0,0) ≠ 0) :
    ∃ l m : L, Falls O l 1 ∧ Falls O m 1 ∧
      ∀ t, P.score (contract (firstRow l g) (firstRow m h)) t ≠ 0 := by
  obtain ⟨x,hn,hx⟩ := H.small
  let c (i j : Bit) (t : Terms n) := contract g h (i,j) * P.a (i,j) t
  obtain ⟨m,hm,em⟩ := avoid hn hx (c 0 0) (c 0 1) (fun t => mul_ne_zero he (H.nonzero _ _))
  obtain ⟨l,hl,el⟩ := avoid hn hx (fun t => m * c 0 0 t + c 0 1 t)
    (fun t => m * c 1 0 t + c 1 1 t) em
  refine ⟨l,m,hl,hm,fun t => ?_⟩
  convert el t using 1
  simp [Batch.score,Fintype.sum_prod_type,Fin.sum_univ_two,c,firstRow,contract]
  ring

theorem lift_matrix (M : PairMat (Red O)) : ∃ A : PairMat L, Drops O A M := by
  choose f h using fun i j => Falls.lift (M i j)
  exact ⟨Matrix.of f,h⟩

theorem lift_chart [Infinite (Red O)] {P : Batch L n} (H : Fixed O P)
    (B : Chart (Red O)) (e : B.q (0,0) ≠ 0) :
    ∃ A : Chart L, Nonempty (Normal O P A B) := by
  obtain ⟨g,dg⟩ := lift_matrix B.g
  obtain ⟨h,dh⟩ := lift_matrix B.h
  have hq : Falls O (contract g h (0,0)) (B.q (0,0)) :=
    ((dg _ _).mul (dh _ _)).add ((dg _ _).mul (dh _ _))
  obtain ⟨l,m,hl,hm,hreg⟩ := regular_rows H (hq.ne e)
  have eg := firstRow_drops hl dg
  have eh := firstRow_drops hm dh
  obtain ⟨ag,bg,hg⟩ := eg.inverse B.gu
  obtain ⟨ah,bh,hh⟩ := eh.inverse B.hv
  let A : Chart L := ⟨_,_,_,_,ag,ah,bg,bh⟩
  exact ⟨A,Normal.make ⟨eg,eh,hg,hh⟩ hreg H.left.1⟩

theorem useful [Infinite (Red O)] {P : Batch L n} (H : Fixed O P) :
    ∃ (p : Roots (Red O)) (A : Chart L), Nonempty (Normal O P A p.chart) := by
  obtain ⟨p⟩ := Roots.exists_roots (Red O)
  exact ⟨p,lift_chart H _ p.q_ne⟩
end Tapes.Rect
