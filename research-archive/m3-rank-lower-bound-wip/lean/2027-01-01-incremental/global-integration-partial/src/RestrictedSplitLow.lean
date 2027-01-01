import FiniteConductorGroups
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Restricted split-permutation flattening with literal first factors
rank one on the support. Native test dimension e forces at least
e*|Q| labels. In equality, every literal split-column fibre lies in
the physical test space, with no station hypothesis. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3SharpPlane Module
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

def restrictedSplitLift (E:Submodule K (Matrix P S K)) :
    (Q→E)→ₗ[K](P×Q×S→K) where
  toFun F x:=(F x.2.1).val x.1 x.2.2
  map_add' F G:=by rfl
  map_smul' c F:=by rfl

theorem restrictedSplitLift_injective (E:Submodule K (Matrix P S K)) :
    Function.Injective (restrictedSplitLift (Q:=Q) E) := by
  intro F G h
  funext q
  apply Subtype.ext
  ext p s
  exact congrFun h (p,q,s)

theorem restrictedSplitLift_rank (E:Submodule K (Matrix P S K)) :
    Module.finrank K (restrictedSplitLift (Q:=Q) E).range=Fintype.card Q*Module.finrank K E := by
  rw [←(LinearEquiv.ofInjective (restrictedSplitLift (Q:=Q) E) (restrictedSplitLift_injective (Q:=Q) E)).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp

def splitLowColumn (T:MatrixTape K P Q S I) (a:I→P→K) (i:I) :
    P×Q×S→K := fun x=>a i x.1*T.V i x.2.1 x.2.2

theorem restricted_split_low_inclusion
    (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G:Finset I) (hG:supported T G E)
    (a:I→P→K) (b:I→Q→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) :
    (restrictedSplitLift (Q:=Q) E).range≤
      Submodule.span K (Set.range fun i:{i // i∈G}=>splitLowColumn T a i.val) := by
  classical
  let L:=Submodule.span K (Set.range fun i:{i // i∈G}=>splitLowColumn T a i.val)
  have hslice (C:E) (q:Q):
      (fun x:P×Q×S=>if x.2.1=q then C.val x.1 x.2.2 else 0)∈L := by
    have he : (fun x:P×Q×S=>if x.2.1=q then C.val x.1 x.2.2 else 0)=
        ∑ i∈G,(T.gamma C.val i*b i q) • splitLowColumn T a i := by
      funext x
      let B:Matrix S Q K:=Matrix.single x.2.2 x.2.1 1
      have hh:=congrFun (congrFun (hT.mul_cycleCB C.val B) x.1) q
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
      have hb (i:I):T.beta B i=T.V i x.2.1 x.2.2 :=
        alpha_coordinate_matrix T.rotate x.2.1 x.2.2 i
      simp_rw [hb] at hh
      have hCB:(C.val*B) x.1 q=(if x.2.1=q then C.val x.1 x.2.2 else 0) := by
        simp [B,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,eq_comm]
      rw [hCB] at hh
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitLowColumn]
      rw [←hh]
      rw [←Finset.sum_subset (Finset.subset_univ G)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hU i hi]
        simp only [Matrix.vecMulVec_apply]
        ring
      · intro i _ hi
        rw [hG C.val C.property i hi,mul_zero,zero_mul]
    rw [he]
    exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  rintro _ ⟨F,rfl⟩
  have he:restrictedSplitLift (Q:=Q) E F=
      ∑ q:Q,(fun x:P×Q×S=>if x.2.1=q then (F q).val x.1 x.2.2 else 0) := by
    funext x
    change (F x.2.1).val x.1 x.2.2 = _
    simp [Finset.sum_apply]
  rw [he]
  exact L.sum_mem (fun q _=>hslice (F q) q)

theorem restricted_split_low_card_bound
    (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G:Finset I) (hG:supported T G E)
    (a:I→P→K) (b:I→Q→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) :
    Fintype.card Q*Module.finrank K E≤G.card := by
  have h:=Submodule.finrank_mono (restricted_split_low_inclusion T hT E G hG a b hU)
  rw [restrictedSplitLift_rank (Q:=Q)] at h
  have hh:=finrank_range_le_card (R:=K) (fun i:{i // i∈G}=>splitLowColumn T a i.val)
  rw [Fintype.card_coe] at hh
  exact h.trans hh

theorem restricted_split_low_exact_fibres
    (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G:Finset I) (hG:supported T G E)
    (a:I→P→K) (b:I→Q→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (he:G.card=Fintype.card Q*Module.finrank K E) :
    ∀ i∈G,∀ q:Q,Matrix.vecMulVec (a i) (fun s=>T.V i q s)∈E := by
  classical
  let L:=Submodule.span K (Set.range fun i:{i // i∈G}=>splitLowColumn T a i.val)
  have hle:(restrictedSplitLift (Q:=Q) E).range≤L:=restricted_split_low_inclusion T hT E G hG a b hU
  have heq:(restrictedSplitLift (Q:=Q) E).range=L := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [restrictedSplitLift_rank (Q:=Q),←he]
    have hh:=finrank_range_le_card (R:=K) (fun i:{i // i∈G}=>splitLowColumn T a i.val)
    rw [Fintype.card_coe] at hh
    exact hh
  intro i hi q
  have hm:splitLowColumn T a i∈L:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  rw [←heq] at hm
  obtain ⟨F,hF⟩:=hm
  have hf:(F q).val=Matrix.vecMulVec (a i) (fun s=>T.V i q s):=by
    ext p s
    exact congrFun hF (p,q,s)
  exact hf ▸ (F q).property

#print axioms restrictedSplitLift_rank
#print axioms restricted_split_low_inclusion
#print axioms restricted_split_low_card_bound
#print axioms restricted_split_low_exact_fibres
end M3Integration
