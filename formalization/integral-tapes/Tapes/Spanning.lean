module
public import Tapes.Tables

/-! Lifted grid points are a basis modulo the total relations. Their coordinates respect reduction. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Shape Module
variable {n d : ℕ} {P : Batch L n} {D : Shape n}

namespace Table
variable (T : Table O P D d)

theorem small {x : Raw L (Lane n) d} {y : Raw (Red O) (Lane n) d}
    {a : D.Slots d → L} (h : T.combine a = takeQ P.total x)
    (hy : Links O x y) (hz : grid (Red O) n d y = 0) : Links O a 0 := by
  by_cases ha : a = 0
  · rw [ha]; exact Links.zero
  obtain ⟨i,b,hi,hb,he⟩ := Falls.normalize O a ha
  by_cases hl : O.valuation (a i) < 1
  · intro j
    have H := (he j).mul (Falls.ofSmall hl)
    rw [div_mul_cancel₀ _ hi,mul_zero] at H
    exact H
  obtain ⟨r,hr⟩ := Falls.exists_of_le (O:=O) (x:=(a i)⁻¹)
    (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt hl))
  have hs : Links O ((a i)⁻¹ • a) b := by
    intro j
    rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    exact he j
  have E := (hs.send (fun j => (T.data j).link)).sub (hy.smul hr)
  have h0 := T.reduction_zero (by rw [map_sub,← T.combine_eq,map_smul,h,map_smul,sub_self]) E
  rw [map_sub,map_smul,hz,smul_zero,sub_zero] at h0
  have F := T.reduce_eq b i
  rw [h0,Pi.zero_apply,hb] at F
  exact False.elim (zero_ne_one F)

theorem coord {x : Raw L (Lane n) d} {y : Raw (Red O) (Lane n) d}
    {a : D.Slots d → L} {i : D.Slots d}
    (h : T.combine a = takeQ P.total x) (hy : Links O x y)
    (hz : grid (Red O) n d y = pin (D.cell i)) : Links O a (pin i) := by
  have e : T.combine (a - pin i) = takeQ P.total (x - (T.data i).x) := by
    rw [map_sub,h,T.combine_pin,vec,map_sub]
  have z := T.small e (hy.sub (T.data i).link) (by rw [map_sub,hz,(T.data i).value,sub_self])
  simpa only [sub_add_cancel,zero_add] using z.add (Links.pin' i)

theorem independent : Function.Injective T.combine := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  by_cases hz : a = 0
  · exact hz
  obtain ⟨i,b,hi,hb,he⟩ := Falls.normalize O a hz
  have hs : Links O ((a i)⁻¹ • a) b := by
    intro j
    rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    exact he j
  have H := T.small (x:=0) (a:=(a i)⁻¹ • a) (by rw [map_smul,ha,smul_zero,map_zero])
    Links.zero (map_zero _)
  have E := congrFun (hs.unique H) i
  exact False.elim (one_ne_zero (hb.symm.trans E))

include T in
theorem dimension :
    finrank L ((rels P.cols d).map (takeQ P.total)) = Fintype.card (D.Slots d) := by
  have hker : LinearMap.ker (takeQ (d:=d) P.total) = rels P.total d :=
    Submodule.ker_mkQ _
  have g := image_rank (takeQ P.total) (rels P.cols d) (by rw [hker]; exact P.contains d)
  rw [hker] at g
  have r := image_rank (grid (Red O) n d) (red O (rels P.cols d))
    (by rw [← T.limit.clean T.upper]; exact red_mono (P.contains _))
  rw [← T.limit.clean T.upper,red_rank,red_rank] at r
  have h := D.cell_marks T.limit.pattern T.lower T.upper
  have h' := congrArg Finset.card h
  rw [card_image_of_injective _ D.cell_injective,card_univ,
    marks_eq (T.limit.fixed.left.2.2 _ T.upper)] at h'
  rw [h',← Nat.add_right_cancel_iff (n:=finrank L (rels P.total d)),g]
  exact r.symm

theorem span : T.combine.range = (rels P.cols d).map (takeQ P.total) := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨a,rfl⟩
    rw [T.combine_eq]
    refine ⟨_,?_,rfl⟩
    rw [send_apply]
    exact Rel.sum _ fun i _ => .smul _ (T.data i).rel
  rw [T.dimension,LinearMap.finrank_range_of_inj T.independent,finrank_pi]

theorem expand {x : Raw L (Lane n) d} (h : Rel P.cols x) :
    ∃ a, T.combine a = takeQ P.total x := by
  change takeQ P.total x ∈ T.combine.range
  rw [T.span]
  exact ⟨x,h,rfl⟩

end Table
end Tapes.Rect
