module
public import Tapes.ExactPiece

/-! Opposite pencils force complementary supports at degree 64. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n d : ℕ} {P : Batch L n} {A : Chart L} {B : Chart (Red O)}

def bands (O : ValuationSubring L) (P : Batch L n) :=
  (marks (shadow O P 64)).image Prod.fst

set_option maxRecDepth 8000 in
theorem band_size (h : Active O P) (hn : n ≤ 7) : n ≤ 2*(bands O P).card := by
  have he : marks (shadow O P 64) ⊆ bands O P ×ˢ (univ : Finset (Box 67 64)) :=
    fun ⦃g⦄ hg => mem_product.mpr ⟨mem_image_of_mem Prod.fst hg,mem_univ _⟩
  have H := card_le_card he
  rw [card_product,card_univ,show Fintype.card (Box 67 64) = 68*65 by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]] at H
  have h' := mark_count h (d:=64) le_rfl
  omega

namespace Normal
variable (N : Normal O P A B)

theorem at_origin (h : Batch.Approaches O P)
    (e : ∀ i j, B.mass 0 64 i j ≠ 0) {l : Fin n} (hl : l ∈ bands O P) (i : Bit) :
    pin (i,l) ∈ red O (LinearMap.range N.U.mulVecLin) := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hl
  obtain ⟨v,hv,he⟩ := marked_lift h hg
  let D := duo B 0 g
  let S := red O (LinearMap.range N.U.mulVecLin)
  have hc (j : Bit) : wing g.1 (D.col j) ∈ S := by
    obtain ⟨c,hc⟩ := N.output_mem (RingHom.id _) 0 hv j
    simp only [vary,zero_smul,add_zero] at hc
    exact ⟨_,⟨c,hc⟩,N.output_drops (RingHom.id _) 0 (RingHom.id _) (fun _ => rfl)
      Falls.zero he j⟩
  let w := D⁻¹ *ᵥ pin i
  have hu : IsUnit D.det := by rw [isUnit_iff_ne_zero,duo_det]; exact e _ _
  have hw : D *ᵥ w = pin i := by
    rw [show w = D⁻¹ *ᵥ pin i from rfl, mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have hw' : ∑ j, w j • wing g.1 (D.col j) = pin (i,g.1) := by
    have ep : wing g.1 (pin i) = (pin (i,g.1) : Lane n → Red O) := by
      ext ⟨a,b⟩; simp [wing,pin,Pi.single_apply,← ite_and,and_comm]
    rw [← ep,← hw,← Reader.col_sum,Fin.sum_univ_two,Fin.sum_univ_two,wing_smul,wing_smul,wing_add]
  rw [← hw']
  exact S.sum_mem fun j _ => S.smul_mem _ (hc j)

theorem paired {v w : Lane n → Red O}
    (hv : v ∈ red O (LinearMap.range N.U.mulVecLin))
    (hw : w ∈ red O (LinearMap.range N.opposite.U.mulVecLin)) :
    w ⬝ᵥ (tile n (exchange (Red O) * hyper (Red O)) *ᵥ v) = 0 := by
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hv
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := hw
  have hz : N.V * N.Jinv * N.U = 0 := by
    simpa [vary] using N.orthogonal (RingHom.id _) 0
  have hq : N.opposite.Uᵀ * (swapper L n * N.Jinv) * N.U = 0 := by
    rw [N.oppositeU,transpose_mul,transpose_transpose,swapper_tr,← Matrix.mul_assoc,
      Matrix.mul_assoc N.V,swapper_sq,Matrix.mul_one,hz]
  have hd := (((Chart.Reduces.exchange' (O:=O)).tile n).mul N.inverse.2.2).mulVec ha
  rw [tile_mul] at hd
  have h' : Falls O (N.opposite.U.mulVecLin b ⬝ᵥ ((swapper L n * N.Jinv) *ᵥ N.U.mulVecLin a))
      (w ⬝ᵥ (tile n (exchange (Red O) * hyper (Red O)) *ᵥ v)) :=
    Falls.sum _ fun i _ => (hb i).mul (hd i)
  rw [mulVecLin_apply,mulVecLin_apply,dotProduct_comm,← dotProduct_transpose_mulVec N.opposite.U,
    mulVec_mulVec,mulVec_mulVec,hq,zero_mulVec,dotProduct_zero] at h'
  exact h'.unique Falls.zero

theorem separate {p : Roots (Red O)} (M : Normal O P A p.chart) (H : Fixed O P) :
    Disjoint (bands O P) (bands O P.flip) := by
  refine disjoint_left.mpr fun l hl hr => ?_
  have h := M.paired (M.at_origin H.left.1 (p.mass_left _) hl 0)
    (M.opposite.at_origin H.right.1 (p.mass_right _) hr 1)
  simp [pin,tile,exchange,hyper,
    Matrix.mul_apply,Fin.sum_univ_two] at h
end Normal

structure Balanced (O : ValuationSubring L) (P : Batch L n) : Prop where
  left : 2*(bands O P).card = n
  right : 2*(bands O P.flip).card = n
  disjoint : Disjoint (bands O P) (bands O P.flip)

theorem balance {p : Roots (Red O)} (M : Normal O P A p.chart) (H : Fixed O P) (hn : n ≤ 7) :
    Balanced O P := by
  have h := M.separate H
  have he := card_le_univ (bands O P ∪ bands O P.flip)
  rw [card_union_of_disjoint h,Fintype.card_fin] at he
  have l := band_size H.left hn
  have r := band_size H.right hn
  exact ⟨by omega,by omega,h⟩
end Tapes.Rect
