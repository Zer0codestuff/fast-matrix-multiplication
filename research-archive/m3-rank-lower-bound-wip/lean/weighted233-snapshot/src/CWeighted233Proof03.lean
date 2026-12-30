import CWeighted233Proof02
import NativePhysicalGauge
import ActualAtoms
import TapeOperations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Canonical source body: Weighted233OldA -/

/-! Exact two old A-solo coordinates, including the a-dependent
second held vector. These force the original two matching classes
and recover the original physical tests, without a=1. -/
namespace M3Weighted233
open M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem old_u_zero (C:Chart K) (h:C.oldAExact):C.uvec 0=![1,0,-1]:=by
  have he: C.residual.V 0=C.P.oldA_V 0:=(h 0).1
  funext r
  change ((Bmat:Mat3 K)*C.residual.V 0) r (firstOther r)=_
  rw [he]
  fin_cases r <;>simp [Bmat,firstOther,Params.oldA_V,basisE,dyad,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three]

theorem old_u_one (C:Chart K) (h:C.oldAExact):C.uvec 1=![1,C.P.a,0]:=by
  have he: C.residual.V 1=C.P.oldA_V 1:=(h 1).1
  funext r
  change ((Bmat:Mat3 K)*C.residual.V 1) r (firstOther r)=_
  rw [he]
  fin_cases r <;>simp [Bmat,firstOther,Params.oldA_V,basisE,dyad,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three]

theorem old_v_zero (C:Chart K) (h:C.oldAExact):C.vvec 0=
    ![-(1+C.P.a)⁻¹,0,(1+C.P.a)⁻¹*C.P.a]:=by
  have he: C.residual.W 0=C.P.oldA_W 0:=(h 0).2
  funext s
  change (Lmat C.P.a*C.residual.W 0) (firstOther s) s=_
  rw [he]
  fin_cases s <;>simp [Lmat,Lnum,firstOther,Params.oldA_W,basisE,dyad,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three] <;>ring

theorem old_v_one (C:Chart K) (h:C.oldAExact):C.vvec 1=
    ![-(1+C.P.a)⁻¹,-(1+C.P.a)⁻¹,0]:=by
  have he: C.residual.W 1=C.P.oldA_W 1:=(h 1).2
  funext s
  change (Lmat C.P.a*C.residual.W 1) (firstOther s) s=_
  rw [he]
  fin_cases s <;>simp [Lmat,Lnum,firstOther,Params.oldA_W,basisE,dyad,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three] <;>ring

theorem old_A_matching (C:Chart K) (h:C.oldAExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0):
    C.matching 0 1 ∧ C.matching 1 2:=by
  constructor
  · rw [Chart.matching,old_u_zero C h,old_v_zero C h]
    constructor <;> refine ⟨by simp,?_⟩ <;>intro i hi <;>
      fin_cases i <;>simp [ha,ha1] at *
  · rw [Chart.matching,old_u_one C h,old_v_one C h]
    constructor <;> refine ⟨by simp,?_⟩ <;>intro i hi <;>
      fin_cases i <;>simp [ha,ha1] at *

theorem old_selector_zero (C:Chart K) (h:C.oldAExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0):
    C.selector 0=dyad (basisE 0) ![1,0,1]:=by
  unfold Chart.selector Chart.product
  rw [old_u_zero C h,old_v_zero C h]
  ext r s
  fin_cases r <;>fin_cases s <;>
    simp [Chart.testOf,Chart.inverseWeightedMatrix,Binv,Hmat,dyad,basisE,Matrix.mul_apply,Matrix.vecMulVec_apply,
      Fin.sum_univ_three] <;>field_simp [ha,ha1] <;>ring

theorem old_selector_one (C:Chart K) (h:C.oldAExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0):
    C.selector 1=dyad (basisE 1) ![1,1,0]:=by
  unfold Chart.selector Chart.product
  rw [old_u_one C h,old_v_one C h]
  ext r s
  fin_cases r <;>fin_cases s <;>
    simp [Chart.testOf,Chart.inverseWeightedMatrix,Binv,Hmat,dyad,basisE,Matrix.mul_apply,Matrix.vecMulVec_apply,
      Fin.sum_univ_three] <;>field_simp [ha,ha1] <;>ring

#print axioms old_A_matching
#print axioms old_selector_zero
#print axioms old_selector_one
end M3Weighted233

/-! Canonical source body: Weighted233PatternsComplete -/

/-! No both-singleton selector and no omitted own-solo coefficient in
a singleton-plus-pair selector. These follow from the actual support
bound, not a generic basis or characteristic assumption. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem singletonVec_nonzero_index {v:Vec3 K} {h i:Fin 3}
    (hs:singletonVec v h) (hi:v i≠0):i=h:=by
  by_contra hn
  exact hi (hs.2 _ hn)

theorem missingVec_not_singleton {v:Vec3 K} {s h:Fin 3}
    (hm:missingVec v s) (hs:singletonVec v h):False:=by
  have hh1:=singletonVec_nonzero_index hs (hm.2 _ (firstOther_ne s))
  have hh2:=singletonVec_nonzero_index hs (hm.2 _ (secondOther_ne s))
  exact other_ne s (hh1.trans hh2.symm)

theorem selector_unknown_of_u_single (C:Chart K) (h:C.oldAExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hu:singletonVec (C.uvec j) i):2≤j.val:=by
  obtain ⟨h0,h1⟩:=old_A_matching C h ha ha1
  by_contra! hsmall
  have hh:j=0∨j=1:=by omega
  rcases hh with rfl|rfl
  · exact missingVec_not_singleton h0.1 hu
  · exact missingVec_not_singleton h1.1 hu

theorem selector_unknown_of_v_single (C:Chart K) (h:C.oldAExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hu:singletonVec (C.vvec j) i):2≤j.val:=by
  obtain ⟨h0,h1⟩:=old_A_matching C h ha ha1
  by_contra! hsmall
  have hh:j=0∨j=1:=by omega
  rcases hh with rfl|rfl
  · exact missingVec_not_singleton h0.2 hu
  · exact missingVec_not_singleton h1.2 hu

theorem triOne_card (P:Params K) (h i:Fin 3):
    (Finset.univ.filter fun l:Fin 6=>P.triH l=h∧P.triI l=i).card≤1:=by
  unfold Params.triH Params.triI
  fin_cases h <;>fin_cases i <;>decide

theorem both_singleton_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (h i:Fin 3) (hu:singletonVec (C.uvec j) h) (hv:singletonVec (C.vvec j) i):False:=by
  let R:Finset (Fin 9):={j}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l=h∧C.P.triI l=i)
  have hsub:=actA_subset_cover C hT ha ha1 j R T {h} {i} (by simp [R])
    (fun l hu0 hv0=>by simp [T,singletonVec_nonzero_index hu hu0,singletonVec_nonzero_index hv hv0])
    (fun l hu0 _=>by simp [singletonVec_nonzero_index hu hu0])
    (fun l hv0 _=>by simp [singletonVec_nonzero_index hv hv0])
  have hc:=Finset.card_le_card hsub
  have hcov:=slotCover_card R T ({h}:Finset (Fin 3)) ({i}:Finset (Fin 3))
  have hTc:T.card≤1:=triOne_card C.P h i
  have hRc:R.card=1:=by simp [R]
  have hsmall:(C.actA j).card≤4:=by simp only [Finset.card_singleton] at hcov;omega
  have he:=testOf_singletonU C (C.uvec j) (C.vvec j) h hu
  exact selector_rankone_small_forbidden C hT ha ha1 hNo j
    (selector_unknown_of_u_single C hOld ha ha1 j h hu) _ _ he hsmall

theorem triRowPair_card (P:Params K) (h s:Fin 3) (hne:h≠s):
    (Finset.univ.filter fun l:Fin 6=>P.triH l=h∧P.triI l≠s).card≤1:=by
  unfold Params.triH Params.triI
  fin_cases h <;>fin_cases s <;>first|contradiction|decide

theorem triColPair_card (P:Params K) (h s:Fin 3) (hne:h≠s):
    (Finset.univ.filter fun l:Fin 6=>P.triI l=h∧P.triH l≠s).card≤1:=by
  unfold Params.triH Params.triI
  fin_cases h <;>fin_cases s <;>first|contradiction|decide

theorem singleton_pair_Bactive (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (h s:Fin 3) (hu:singletonVec (C.uvec j) h) (hv:missingVec (C.vvec j) s):
    C.P.g (C.vvec j) h≠0:=by
  intro hz
  have hne:h≠s:=by
    intro he;apply hu.1
    rw [he];exact (primary_missing C hT ha ha1 j s hv).1
  let R:Finset (Fin 9):={j}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l=h∧C.P.triI l≠s)
  let D:Finset (Fin 3):=Finset.univ.erase s
  have hsub:=actA_subset_cover C hT ha ha1 j R T ∅ D (by simp [R])
    (fun l hu0 hv0=>by
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨singletonVec_nonzero_index hu hu0,fun he=>hv0 (he.symm ▸ hv.1)⟩)
    (fun l hu0 hg=>by
      have he:=singletonVec_nonzero_index hu hu0
      subst l;exact False.elim (hg hz))
    (fun l hv0 _=>Finset.mem_erase.mpr ⟨fun he=>hv0 (he.symm ▸ hv.1),Finset.mem_univ _⟩)
  have hc:=Finset.card_le_card hsub
  have hcov:=slotCover_card R T ∅ D
  have hTc:T.card≤1:=triRowPair_card C.P h s hne
  have hRc:R.card=1:=by simp [R]
  have hDc:D.card=2:=by simp [D,Finset.card_erase_of_mem]
  have hsmall:(C.actA j).card≤4:=by simp only [Finset.card_empty] at hcov;omega
  have he:=testOf_singletonU C (C.uvec j) (C.vvec j) h hu
  exact selector_rankone_small_forbidden C hT ha ha1 hNo j
    (selector_unknown_of_u_single C hOld ha ha1 j h hu) _ _ he hsmall

theorem pair_singleton_Cactive (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (h s:Fin 3) (hu:missingVec (C.uvec j) s) (hv:singletonVec (C.vvec j) h):
    C.P.f (C.uvec j) h≠0:=by
  intro hz
  have hne:h≠s:=by
    intro he;apply hv.1
    rw [he];exact (mirror_missing C hT ha ha1 j s hu).1
  let R:Finset (Fin 9):={j}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triI l=h∧C.P.triH l≠s)
  let B:Finset (Fin 3):=Finset.univ.erase s
  have hsub:=actA_subset_cover C hT ha ha1 j R T B ∅ (by simp [R])
    (fun l hu0 hv0=>by
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨singletonVec_nonzero_index hv hv0,fun he=>hu0 (he.symm ▸ hu.1)⟩)
    (fun l hu0 _=>Finset.mem_erase.mpr ⟨fun he=>hu0 (he.symm ▸ hu.1),Finset.mem_univ _⟩)
    (fun l hv0 hf=>by
      have he:=singletonVec_nonzero_index hv hv0
      subst l;exact False.elim (hf hz))
  have hc:=Finset.card_le_card hsub
  have hcov:=slotCover_card R T B ∅
  have hTc:T.card≤1:=triColPair_card C.P h s hne
  have hRc:R.card=1:=by simp [R]
  have hBc:B.card=2:=by simp [B,Finset.card_erase_of_mem]
  have hsmall:(C.actA j).card≤4:=by simp only [Finset.card_empty] at hcov;omega
  have he:=testOf_singletonV C (C.uvec j) (C.vvec j) h hv
  exact selector_rankone_small_forbidden C hT ha ha1 hNo j
    (selector_unknown_of_v_single C hOld ha ha1 j h hv) _ _ he hsmall

#print axioms both_singleton_forbidden
#print axioms singleton_pair_Bactive
#print axioms pair_singleton_Cactive
end M3Weighted233

/-! Canonical source body: Weighted233StarCounts -/
/-! Exact star support counts and the exceptional-shear directions.
The three scalar own forms are nonzero on their singleton axes,
and row/column zero never misses an exceptional outside lane. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem f_own_single_nz (P:Params K) (ha:P.a≠0) (u:Vec3 K) (h:Fin 3)
    (hu:singletonVec u h):P.f u h≠0:=by
  fin_cases h
  · simp [Params.f,hu.2 1 (by decide),hu.2 2 (by decide),hu.1] <;>exact hu.1
  · simp [Params.f,hu.2 0 (by decide),hu.2 2 (by decide),hu.1,ha] <;>exact hu.1
  · simp [Params.f,hu.2 0 (by decide),hu.2 1 (by decide),hu.1,ha] <;>exact hu.1
theorem g_own_single_nz (P:Params K) (ha:P.a≠0) (v:Vec3 K) (h:Fin 3)
    (hv:singletonVec v h):P.g v h≠0:=by
  fin_cases h
  · simp [Params.g,hv.2 1 (by decide),hv.2 2 (by decide),hv.1] <;>exact hv.1
  · simp [Params.g,hv.2 0 (by decide),hv.2 2 (by decide),hv.1,ha] <;>exact hv.1
  · simp [Params.g,hv.2 0 (by decide),hv.2 1 (by decide),hv.1,ha] <;>exact hv.1
theorem f_zero_single_nz (P:Params K) (ha:P.a≠0) (u:Vec3 K) (h:Fin 3)
    (hu:singletonVec u h):P.f u 0≠0:=by
  fin_cases h
  · simp [Params.f,hu.2 1 (by decide),hu.2 2 (by decide),hu.1] <;>exact hu.1
  · simp [Params.f,hu.2 0 (by decide),hu.2 2 (by decide),hu.1,ha] <;>exact hu.1
  · simp [Params.f,hu.2 0 (by decide),hu.2 1 (by decide),hu.1] <;>exact hu.1
theorem g_zero_single_nz (P:Params K) (ha:P.a≠0) (v:Vec3 K) (h:Fin 3)
    (hv:singletonVec v h):P.g v 0≠0:=by
  fin_cases h
  · simp [Params.g,hv.2 1 (by decide),hv.2 2 (by decide),hv.1] <;>exact hv.1
  · simp [Params.g,hv.2 0 (by decide),hv.2 2 (by decide),hv.1] <;>exact hv.1
  · simp [Params.g,hv.2 0 (by decide),hv.2 1 (by decide),hv.1,ha] <;>exact hv.1

noncomputable def Chart.Uoutside (C:Chart K) (j:Fin 9) (h:Fin 3):Finset (Fin 3):=
  Finset.univ.filter (fun i=>i≠h∧C.P.f (C.uvec j) i≠0)
noncomputable def Chart.Voutside (C:Chart K) (j:Fin 9) (h:Fin 3):Finset (Fin 3):=
  Finset.univ.filter (fun i=>i≠h∧C.P.g (C.vvec j) i≠0)

theorem triRow_card (P:Params K) (h:Fin 3):
    (Finset.univ.filter fun l:Fin 6=>P.triH l=h).card=2:=by unfold Params.triH;fin_cases h <;>decide
theorem triCol_card (P:Params K) (h:Fin 3):
    (Finset.univ.filter fun l:Fin 6=>P.triI l=h).card=2:=by unfold Params.triI;fin_cases h <;>decide

theorem uStar_support_count (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    (C.actA j).card=4+(C.Uoutside j h).card+(if C.P.g (C.vvec j) h=0 then 0 else 1):=by
  classical
  have ht:(Finset.univ.filter fun l:Fin 6=>C.uvec j (C.P.triH l)≠0∧C.vvec j (C.P.triI l)≠0)=
      Finset.univ.filter (fun l:Fin 6=>C.P.triH l=h):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun hz=>singletonVec_nonzero_index hs.1 hz.1
    · intro he;refine ⟨?_,hs.2 _⟩;rw [he];exact hs.1.1
  have hU:(Finset.univ.filter fun l:Fin 3=>C.uvec j l≠0∧C.P.g (C.vvec j) l≠0)=
      if C.P.g (C.vvec j) h=0 then ∅ else {h}:=by
    ext l
    by_cases hz:C.P.g (C.vvec j) h=0 <;> by_cases he:l=h <;>
      simp [hz,he,hs.1.1,hs.1.2] 
  have hV:(Finset.univ.filter fun l:Fin 3=>C.vvec j l≠0∧C.P.f (C.uvec j) l≠0)=
      insert h (C.Uoutside j h):=by
    ext l;by_cases he:l=h
    · subst l;simp [hs.2 h,f_own_single_nz C.P ha _ _ hs.1]
    · simp [Chart.Uoutside,he,hs.2 l]
  have hO:h∉C.Uoutside j h:=by simp [Chart.Uoutside]
  rw [actA_count C hT ha ha1 j,ht,triRow_card,hV,Finset.card_insert_of_notMem hO,hU]
  split <;> simp <;>omega

theorem vStar_support_count (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    (C.actA j).card=4+(C.Voutside j h).card+(if C.P.f (C.uvec j) h=0 then 0 else 1):=by
  classical
  have ht:(Finset.univ.filter fun l:Fin 6=>C.uvec j (C.P.triH l)≠0∧C.vvec j (C.P.triI l)≠0)=
      Finset.univ.filter (fun l:Fin 6=>C.P.triI l=h):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun hz=>singletonVec_nonzero_index hs.2 hz.2
    · intro he;refine ⟨hs.1 _,?_⟩;rw [he];exact hs.2.1
  have hV:(Finset.univ.filter fun l:Fin 3=>C.vvec j l≠0∧C.P.f (C.uvec j) l≠0)=
      if C.P.f (C.uvec j) h=0 then ∅ else {h}:=by
    ext l
    by_cases hz:C.P.f (C.uvec j) h=0 <;> by_cases he:l=h <;>
      simp [hz,he,hs.2.1,hs.2.2]
  have hU:(Finset.univ.filter fun l:Fin 3=>C.uvec j l≠0∧C.P.g (C.vvec j) l≠0)=
      insert h (C.Voutside j h):=by
    ext l;by_cases he:l=h
    · subst l;simp [hs.1 h,g_own_single_nz C.P ha _ _ hs.2]
    · simp [Chart.Voutside,he,hs.1 l]
  have hO:h∉C.Voutside j h:=by simp [Chart.Voutside]
  rw [actA_count C hT ha ha1 j,ht,triCol_card,hU,Finset.card_insert_of_notMem hO,hV]
  split <;> simp <;>omega

theorem Uoutside_small_exception (C:Chart K) (ha:C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.uStar j h) (ho:(C.Uoutside j h).card≤1):
    (h=1∧C.P.e=0)∨(h=2∧C.P.d=0):=by
  have hnon:=f_zero_single_nz C.P ha _ _ hs.1
  fin_cases h
  · have h1:C.P.f (C.uvec j) 1≠0:=by
      simp [Params.f,hs.1.2 1 (by decide),hs.1.2 2 (by decide),hs.1.1] <;>exact hs.1.1
    have h2:C.P.f (C.uvec j) 2≠0:=by
      simp [Params.f,hs.1.2 1 (by decide),hs.1.2 2 (by decide),hs.1.1,ha] <;>exact hs.1.1
    have hS:({1,2}:Finset (Fin 3))⊆C.Uoutside j 0:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Uoutside,h1,h2]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Uoutside j 0).card≤1 at ho
    omega
  · left;refine ⟨rfl,?_⟩
    by_contra hn
    have h2:C.P.f (C.uvec j) 2≠0:=by
      simp [Params.f,hs.1.2 0 (by decide),hs.1.2 2 (by decide),hs.1.1,ha,hn,mul_ne_zero_iff] <;>exact hs.1.1
    have hS:({0,2}:Finset (Fin 3))⊆C.Uoutside j 1:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Uoutside,hnon,h2]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Uoutside j 1).card≤1 at ho
    omega
  · right;refine ⟨rfl,?_⟩
    by_contra hn
    have h1:C.P.f (C.uvec j) 1≠0:=by
      simp [Params.f,hs.1.2 0 (by decide),hs.1.2 1 (by decide),hs.1.1,ha,hn,mul_ne_zero_iff] <;>exact hs.1.1
    have hS:({0,1}:Finset (Fin 3))⊆C.Uoutside j 2:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Uoutside,hnon,h1]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Uoutside j 2).card≤1 at ho
    omega

theorem Voutside_small_exception (C:Chart K) (ha:C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.vStar j h) (ho:(C.Voutside j h).card≤1):
    (h=1∧C.P.c=0)∨(h=2∧C.P.b=0):=by
  have hnon:=g_zero_single_nz C.P ha _ _ hs.2
  fin_cases h
  · have h1:C.P.g (C.vvec j) 1≠0:=by
      simp [Params.g,hs.2.2 1 (by decide),hs.2.2 2 (by decide),hs.2.1,ha] <;>exact hs.2.1
    have h2:C.P.g (C.vvec j) 2≠0:=by
      simp [Params.g,hs.2.2 1 (by decide),hs.2.2 2 (by decide),hs.2.1] <;>exact hs.2.1
    have hS:({1,2}:Finset (Fin 3))⊆C.Voutside j 0:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Voutside,h1,h2]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Voutside j 0).card≤1 at ho
    omega
  · left;refine ⟨rfl,?_⟩
    by_contra hn
    have h2:C.P.g (C.vvec j) 2≠0:=by
      simp [Params.g,hs.2.2 0 (by decide),hs.2.2 2 (by decide),hs.2.1,ha,hn,mul_ne_zero_iff] <;>exact hs.2.1
    have hS:({0,2}:Finset (Fin 3))⊆C.Voutside j 1:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Voutside,hnon,h2]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Voutside j 1).card≤1 at ho
    omega
  · right;refine ⟨rfl,?_⟩
    by_contra hn
    have h1:C.P.g (C.vvec j) 1≠0:=by
      simp [Params.g,hs.2.2 0 (by decide),hs.2.2 1 (by decide),hs.2.1,ha,hn,mul_ne_zero_iff] <;>exact hs.2.1
    have hS:({0,1}:Finset (Fin 3))⊆C.Voutside j 2:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;>simp [Chart.Voutside,hnon,h1]
    have hh:=Finset.card_le_card hS
    simp at hh
    change (C.Voutside j 2).card≤1 at ho
    omega

#print axioms uStar_support_count
#print axioms vStar_support_count
#print axioms Uoutside_small_exception
#print axioms Voutside_small_exception
end M3Weighted233

/-! Canonical source body: Weighted233Gauge -/

/-! A simultaneous three-physical-axis change and a literal per-term
nonzero rescaling. These are exact tape transformations, not an
assumption that a weighted normal form preserves the rank decomposition. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I]

structure Gauge3 (K:Type*) [Field K] where
  P:Mat3 K
  Pi:Mat3 K
  Q:Mat3 K
  Qi:Mat3 K
  S:Mat3 K
  Si:Mat3 K
  PPi:P*Pi=1
  PiP:Pi*P=1
  QQi:Q*Qi=1
  QiQ:Qi*Q=1
  SSi:S*Si=1
  SiS:Si*S=1

def Gauge3.applyTape (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    MatrixTape K (Fin 3) (Fin 3) (Fin 3) I :=
  ⟨fun i=>G.P*T.U i*G.Qi,fun i=>G.Q*T.V i*G.Si,fun i=>G.S*T.W i*G.Pi⟩

theorem Gauge3.exact (G:Gauge3 K)
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact):
    (G.applyTape T).BrentExact:=by
  let T1:=T.gaugePS G.P G.Pi G.Si G.S
  have h1:T1.BrentExact:= h.gaugePS _ _ _ _ G.PPi G.SSi
  let T2:=T1.rotate.gaugePS G.Q G.Qi 1 1
  have h2:T2.BrentExact:=h1.rotate.gaugePS _ _ _ _ (by exact G.QQi) (by simp)
  have he:T2.rotate.rotate=G.applyTape T:=by
    simp [T2,T1,MatrixTape.gaugePS,MatrixTape.rotate,Gauge3.applyTape,Matrix.mul_assoc]
  rw [←he]
  exact h2.rotate.rotate

theorem Gauge3.alpha (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (A:Mat3 K) (i:I):
    (G.applyTape T).alpha A i=T.alpha (G.Qi*A*G.P) i:=by
  change Matrix.trace (A*(G.P*T.U i*G.Qi))=Matrix.trace ((G.Qi*A*G.P)*T.U i)
  rw [←Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem Gauge3.beta (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (B:Mat3 K) (i:I):
    (G.applyTape T).beta B i=T.beta (G.Si*B*G.Q) i:=by
  change Matrix.trace (B*(G.Q*T.V i*G.Si))=Matrix.trace ((G.Si*B*G.Q)*T.V i)
  rw [←Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem Gauge3.gamma (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (C:Mat3 K) (i:I):
    (G.applyTape T).gamma C i=T.gamma (G.Pi*C*G.S) i:=by
  change Matrix.trace (C*(G.S*T.W i*G.Pi))=Matrix.trace ((G.Pi*C*G.S)*T.W i)
  rw [←Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem mat_mulVec_ne_zero (M N:Mat3 K) (h:N*M=1) (u:Vec3 K) (hu:u≠0):
    M.mulVec u≠0:=by
  intro hz;apply hu
  calc
    u=(N*M).mulVec u:=by rw [h,Matrix.one_mulVec]
    _=N.mulVec (M.mulVec u):=by rw [Matrix.mulVec_mulVec]
    _=0:=by rw [hz,Matrix.mulVec_zero]

theorem vecMul_mat_ne_zero (M N:Mat3 K) (h:M*N=1) (u:Vec3 K) (hu:u≠0):
    Matrix.vecMul u M≠0:=by
  intro hz;apply hu
  calc
    u=Matrix.vecMul u (M*N):=by rw [h,Matrix.vecMul_one]
    _=Matrix.vecMul (Matrix.vecMul u M) N:=by rw [Matrix.vecMul_vecMul]
    _=0:=by rw [hz,Matrix.zero_vecMul]

theorem Gauge3.alpha_outer_support [DecidableEq I] (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (q p:Vec3 K):
    activeSlice (G.applyTape T).rotate (dyad q p)=
      activeSlice T.rotate (dyad (G.Qi.mulVec q) (Matrix.vecMul p G.P)):=by
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((G.applyTape T).alpha (dyad q p) i≠0)↔
    T.alpha (dyad (G.Qi.mulVec q) (Matrix.vecMul p G.P)) i≠0
  rw [G.alpha]
  simp [dyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

/-- Every A atom obtained after a physical coordinate change already was
an actual A atom of the untransformed exact tape. -/
theorem Gauge3.Aatom_old [DecidableEq I] (G:Gauge3 K)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (F:Finset I)
    (h:CAtom (G.applyTape T).rotate F):CAtom T.rotate F:=by
  rcases h with ⟨h3,q,p,hq,hp,hs⟩
  refine ⟨h3,G.Qi.mulVec q,Matrix.vecMul p G.P,mat_mulVec_ne_zero _ _ G.QQi q hq,
    vecMul_mat_ne_zero _ _ G.PPi p hp,?_⟩
  change activeSlice T.rotate (dyad (G.Qi.mulVec q) (Matrix.vecMul p G.P))=F
  rw [← G.alpha_outer_support T q p]
  exact hs

/-- Literal nonzero term scalars with exact product constraint. -/
def scaleTape (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (u v w:I→K):
    MatrixTape K (Fin 3) (Fin 3) (Fin 3) I:=
  ⟨fun i=>u i • T.U i,fun i=>v i • T.V i,fun i=>w i • T.W i⟩

theorem scaleTape_exact {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (u v w:I→K) (hunit:∀i,u i*v i*w i=1):
    (scaleTape T u v w).BrentExact:=by
  intro p q q' s s' p'
  have he (i:I):
      (scaleTape T u v w).U i p q*(scaleTape T u v w).V i q' s*(scaleTape T u v w).W i s' p'
      =T.U i p q*T.V i q' s*T.W i s' p':=by
    simp only [scaleTape,Matrix.smul_apply,smul_eq_mul]
    calc
      _=(u i*v i*w i)*(T.U i p q*T.V i q' s*T.W i s' p'):=by ring
      _=_:=by rw [hunit,one_mul]
  simp_rw [he]
  exact h p q q' s s' p'

theorem scaleTape_alpha (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (u v w:I→K)
    (A:Mat3 K) (i:I):(scaleTape T u v w).alpha A i=u i*T.alpha A i:=by
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,scaleTape,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro q hq
  apply Finset.sum_congr rfl;intro p hp
  ring

theorem scaleTape_Aatom_old [DecidableEq I]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (u v w:I→K)
    (hu:∀i,u i≠0) (F:Finset I)
    (h:CAtom (scaleTape T u v w).rotate F):CAtom T.rotate F:=by
  rcases h with ⟨h3,q,p,hq,hp,hs⟩
  refine ⟨h3,q,p,hq,hp,?_⟩
  have he:activeSlice (scaleTape T u v w).rotate (dyad q p)=activeSlice T.rotate (dyad q p):=by
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    change ((scaleTape T u v w).alpha (dyad q p) i≠0)↔(T.alpha (dyad q p) i≠0)
    rw [scaleTape_alpha]
    simp [hu]
  change activeSlice (scaleTape T u v w).rotate (dyad q p)=F at hs
  rw [he] at hs
  exact hs

#print axioms Gauge3.exact
#print axioms Gauge3.Aatom_old
#print axioms scaleTape_exact
#print axioms scaleTape_Aatom_old
end M3Weighted233

/-! Canonical source body: Weighted233Frame -/

/-! Pair-interaction gauge formulas. The nonzero input entries are the
physical station pairings, and the zero entries are supplied by their
missing graph edges. Neither a genericity assumption nor characteristic
zero is used. -/
namespace M3Weighted233
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem Tcol_det (a:K):(Tcol a).det=1+a:=by
  rw [Matrix.det_fin_three]
  simp [Tcol] <;> ring

/-- All six off-diagonal entries are units. A unique remaining
parameter is forced by the literal invertible pairing matrix. -/
theorem offdiag_gauge (M:Mat3 K)
    (hz:∀i,M i i=0) (hn:∀i j,i≠j→M i j≠0) (hd:M.det≠0):
    ∃r c:Vec3 K,∃a:K,(∀i,r i≠0)∧(∀i,c i≠0)∧a≠0∧1+a≠0∧
      Matrix.diagonal r*M*Matrix.diagonal c=Tcol a:=by
  classical
  have h01:=hn 0 1 (by decide);have h02:=hn 0 2 (by decide)
  have h10:=hn 1 0 (by decide);have h12:=hn 1 2 (by decide)
  have h20:=hn 2 0 (by decide);have h21:=hn 2 1 (by decide)
  let C2:=M 1 0/M 1 2
  let R0:=(M 0 2*C2)⁻¹
  let C1:=(R0*M 0 1)⁻¹
  let r:Vec3 K:=![R0,(M 1 0)⁻¹,(M 2 0)⁻¹]
  let c:Vec3 K:=![1,C1,C2]
  let a:K:=(M 2 0)⁻¹*M 2 1*C1
  have hC2:C2≠0:=div_ne_zero h10 h12
  have hR0:R0≠0:=inv_ne_zero (mul_ne_zero h02 hC2)
  have hC1:C1≠0:=inv_ne_zero (mul_ne_zero hR0 h01)
  have hr:∀i,r i≠0:=by intro i;fin_cases i <;>simp [r,hR0,h10,h20]
  have hc:∀i,c i≠0:=by intro i;fin_cases i <;>simp [c,hC1,hC2]
  have ha:a≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero h20) h21) hC1
  have he:Matrix.diagonal r*M*Matrix.diagonal c=Tcol a:=by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>simp [Tcol,r,c,a,hz,R0,C1,C2,h01,h02,h10,h12,h20] <;>field_simp <;>ring
  have hdet: (Matrix.diagonal r*M*Matrix.diagonal c).det≠0:=by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>hr i)) hd)
      (Finset.prod_ne_zero_iff.mpr (fun i _=>hc i))
  rw [he,Tcol_det] at hdet
  exact ⟨r,c,a,hr,hc,ha,hdet,he⟩

/-- The incomplete A-row bank in coordinates of the three C columns:
nonzero row normalization and diagonal reweighting give p0,p1. -/
theorem two_row_gauge (p0 p1:Vec3 K)
    (h00:p0 0≠0) (h01:p0 1=0) (h02:p0 2≠0)
    (h10:p1 0≠0) (h11:p1 1≠0) (h12:p1 2=0):
    ∃s0 s1:K,∃d:Vec3 K,s0≠0∧s1≠0∧(∀i,d i≠0)∧
      s0 • Matrix.vecMul p0 (Matrix.diagonal d)=![1,0,1]∧
      s1 • Matrix.vecMul p1 (Matrix.diagonal d)=![1,1,0]:=by
  let d:Vec3 K:=![1,p1 0/p1 1,p0 0/p0 2]
  refine ⟨(p0 0)⁻¹,(p1 0)⁻¹,d,inv_ne_zero h00,inv_ne_zero h10,?_,?_,?_⟩
  · intro j;fin_cases j <;>simp [d,h10,h11,h00,h02]
  · funext j
    rw [Pi.smul_apply,smul_eq_mul,Matrix.vecMul_diagonal]
    fin_cases j <;> simp [d,h00,h01,h02] <;> field_simp [h00,h02]
  · funext j
    rw [Pi.smul_apply,smul_eq_mul,Matrix.vecMul_diagonal]
    fin_cases j <;> simp [d,h10,h11,h12] <;> field_simp [h10,h11]

/-- Row interactions in the Q coordinate frame. The first pair intersects
B0 and B2, the second B0 and B1; a simultaneous diagonal row rescaling
makes the two normalized interactions exactly columns 0 and 1 of Bmat. -/
theorem two_col_gauge (u0 u1:Vec3 K)
    (h00:u0 0≠0) (h01:u0 1=0) (h02:u0 2≠0)
    (h10:u1 0≠0) (h11:u1 1≠0) (h12:u1 2=0):
    ∃s0 s1:K,∃d:Vec3 K,s0≠0∧s1≠0∧(∀i,d i≠0)∧
      (Matrix.diagonal d).mulVec (s0 • u0)=Bmat.col 0∧
      (Matrix.diagonal d).mulVec (s1 • u1)=Bmat.col 1:=by
  let d:Vec3 K:=![1,u1 0/u1 1,u0 0/u0 2]
  refine ⟨(u0 0)⁻¹,(u1 0)⁻¹,d,inv_ne_zero h00,inv_ne_zero h10,?_,?_,?_⟩
  · intro j;fin_cases j <;>simp [d,h10,h11,h00,h02]
  · funext j
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    fin_cases j <;> simp [d,Bmat,Matrix.col,h00,h01,h02] <;> field_simp [h00,h02]
  · funext j
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    fin_cases j <;> simp [d,Bmat,Matrix.col,h10,h11,h12] <;> field_simp [h10,h11]

#print axioms Tcol_det
#print axioms offdiag_gauge
#print axioms two_row_gauge
#print axioms two_col_gauge
end M3Weighted233

/-! Canonical source body: Weighted233GaugeSupports -/

/-! All three actual station supports under matched outer tests.
The physical and test-axis rescalings are separate, and each scale
is required to be nonzero. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem scaleOuter_support (T:Tape) (a r:Vec3 K) (c d:K)
    (hc:c≠0) (hd:d≠0):
    activeSlice T (dyad (c • a) (d • r))=activeSlice T (dyad a r):=by
  have he:dyad (c • a) (d • r)=(c*d) • dyad a r:=by
    ext i j;simp [dyad,Matrix.vecMulVec_apply] <;> ring
  rw [he]
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←T.gammaLin_apply,←T.gammaLin_apply,map_smul]
  simp [Pi.smul_apply,smul_eq_mul,hc,hd]

theorem Gauge3.matchedA (G:Gauge3 K) (T:Tape) (q p:Vec3 K):
    activeSlice (G.applyTape T).rotate
      (dyad (G.Q.mulVec q) (Matrix.vecMul p G.Pi))=activeSlice T.rotate (dyad q p):=by
  rw [G.alpha_outer_support T]
  rw [Matrix.mulVec_mulVec,G.QiQ,Matrix.one_mulVec,
    Matrix.vecMul_vecMul,G.PiP,Matrix.vecMul_one]

theorem Gauge3.matchedB (G:Gauge3 K) (T:Tape) (t r:Vec3 K):
    activeSlice (G.applyTape T).rotate.rotate
      (dyad (G.S.mulVec t) (Matrix.vecMul r G.Qi))=activeSlice T.rotate.rotate (dyad t r):=by
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((G.applyTape T).beta (dyad (G.S.mulVec t) (Matrix.vecMul r G.Qi)) i≠0)↔
    T.beta (dyad t r) i≠0
  rw [G.beta]
  rw [dyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.mulVec_mulVec,G.SiS,
    Matrix.one_mulVec,Matrix.vecMul_vecMul,G.QiQ,Matrix.vecMul_one]
  rfl

theorem Gauge3.matchedC (G:Gauge3 K) (T:Tape) (a s:Vec3 K):
    activeSlice (G.applyTape T)
      (dyad (G.P.mulVec a) (Matrix.vecMul s G.Si))=activeSlice T (dyad a s):=by
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,G.gamma]
  rw [dyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.mulVec_mulVec,G.PiP,
    Matrix.one_mulVec,Matrix.vecMul_vecMul,G.SiS,Matrix.vecMul_one]
  rfl

theorem scaleTape_Batom_old (T:Tape) (u v w:I→K) (hv:∀i,v i≠0) (F:Finset I)
    (h:CAtom (scaleTape T u v w).rotate.rotate F):CAtom T.rotate.rotate F:=by
  rcases h with ⟨h3,q,p,hq,hp,hs⟩
  refine ⟨h3,q,p,hq,hp,?_⟩
  have he:activeSlice (scaleTape T u v w).rotate.rotate (Matrix.vecMulVec q p)=
      activeSlice T.rotate.rotate (Matrix.vecMulVec q p):=by
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    have hh:(scaleTape T u v w).beta (Matrix.vecMulVec q p) i=v i*T.beta (Matrix.vecMulVec q p) i:=by
      simp only [MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,scaleTape,
        Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro q hq
      apply Finset.sum_congr rfl;intro p hp
      ring
    change ((scaleTape T u v w).beta (Matrix.vecMulVec q p) i≠0)↔
      T.beta (Matrix.vecMulVec q p) i≠0
    rw [hh]
    simp [hv]
  rwa [he] at hs

theorem frame_col_eval (M:Mat3 K) (j:Fin 3):M.mulVec (basisE j)=M.col j:=by
  funext i
  simp [Matrix.mulVec,dotProduct,basisE,Matrix.col]

theorem frame_row_eval (M:Mat3 K) (j:Fin 3):Matrix.vecMul (basisE j) M=M.row j:=by
  funext i
  simp [Matrix.vecMul,dotProduct,basisE,Matrix.row]

structure Frame3 (K:Type*) [Field K] where
  M:Mat3 K
  N:Mat3 K
  MN:M*N=1
  NM:N*M=1

def Frame3.symm (F:Frame3 K):Frame3 K:=⟨F.N,F.M,F.NM,F.MN⟩

def Frame3.mul (F G:Frame3 K):Frame3 K where
  M:=F.M*G.M
  N:=G.N*F.N
  MN:=by
    calc
      (F.M*G.M)*(G.N*F.N)=F.M*(G.M*G.N)*F.N:=by simp [Matrix.mul_assoc]
      _=1:=by rw [G.MN,Matrix.mul_one,F.MN]
  NM:=by
    calc
      (G.N*F.N)*(F.M*G.M)=G.N*(F.N*F.M)*G.M:=by simp [Matrix.mul_assoc]
      _=1:=by rw [F.NM,Matrix.mul_one,G.NM]

noncomputable def Frame3.ofUnit (M:Mat3 K) (h:IsUnit M):Frame3 K:=
  ⟨M,↑h.unit⁻¹,h.mul_val_inv,h.val_inv_mul⟩
noncomputable def Frame3.ofCols (v:Fin 3→Vec3 K) (h:LinearIndependent K v):Frame3 K:=
  Frame3.ofUnit (fun i j=>v j i) (Matrix.linearIndependent_col_iff_isUnit.mp h)
noncomputable def Frame3.ofRows (v:Fin 3→Vec3 K) (h:LinearIndependent K v):Frame3 K:=
  Frame3.ofUnit (fun i j=>v i j) (Matrix.linearIndependent_row_iff_isUnit.mp h)

def Frame3.diag (v:Vec3 K) (hv:∀i,v i≠0):Frame3 K where
  M:=Matrix.diagonal v
  N:=Matrix.diagonal (fun i=>(v i)⁻¹)
  MN:=by rw [Matrix.diagonal_mul_diagonal];ext i j;by_cases hij:i=j <;> simp [hij,hv,Matrix.one_apply]
  NM:=by rw [Matrix.diagonal_mul_diagonal];ext i j;by_cases hij:i=j <;> simp [hij,hv,Matrix.one_apply]

def Bframe : Frame3 K:=⟨Bmat,Binv,Bmat_Binv,Binv_Bmat⟩

theorem frame_inverse_col (F:Frame3 K) (j:Fin 3):F.N.mulVec (F.M.col j)=basisE j:=by
  rw [←frame_col_eval,Matrix.mulVec_mulVec,F.NM,Matrix.one_mulVec]

theorem frame_inverse_row (F:Frame3 K) (j:Fin 3):Matrix.vecMul (F.M.row j) F.N=basisE j:=by
  rw [←frame_row_eval,Matrix.vecMul_vecMul,F.MN,Matrix.vecMul_one]

#print axioms scaleOuter_support
#print axioms Gauge3.matchedA
#print axioms Gauge3.matchedB
#print axioms Gauge3.matchedC
#print axioms Frame3.ofCols
#print axioms Frame3.ofRows
#print axioms Frame3.diag
end M3Weighted233

/-! Canonical source body: Weighted233StarAxes -/

/-! Two triangle companions and the remaining solo are a literal
physical basis in each station, irrespective of its free shear. -/
namespace M3Weighted233
open M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def bwFirst:Fin 3→Fin 6:=![0,3,1]
def bwSecond:Fin 3→Fin 6:=![2,4,5]
def cvFirst:Fin 3→Fin 6:=![1,2,0]
def cvSecond:Fin 3→Fin 6:=![3,5,4]
def bwSoloRows : Fin 3→Vec3 K:=![-basisE 0,-basisE 1,basisE 2]
def cvSoloCols : Fin 3→Vec3 K:=![basisE 2,![0,1,-1],![-1,0,1]]

def Chart.bwRows (C:Chart K) (h:Fin 3):Fin 3→Vec3 K:=
  ![C.P.triWRow (bwFirst h), C.P.triWRow (bwSecond h),bwSoloRows h]
def Chart.cvCols (C:Chart K) (h:Fin 3):Fin 3→Vec3 K:=
  ![C.P.triVCol (cvFirst h), C.P.triVCol (cvSecond h),cvSoloCols h]

theorem bwRows_independent (C:Chart K) (h:Fin 3):LinearIndependent K (C.bwRows h):=by
  apply Matrix.linearIndependent_row_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero]
  let M:Mat3 K:=Matrix.of (C.bwRows h)
  change M.det≠0
  rw [Matrix.det_fin_three M]
  fin_cases h <;>simp [M,Chart.bwRows,bwFirst,bwSecond,bwSoloRows,Params.triWRow,basisE] <;> ring_nf <;> simp

theorem cvCols_independent (C:Chart K) (h:Fin 3):LinearIndependent K (C.cvCols h):=by
  apply Matrix.linearIndependent_row_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero]
  let M:Mat3 K:=Matrix.of (C.cvCols h)
  change M.det≠0
  rw [Matrix.det_fin_three M]
  fin_cases h <;>simp [M,Chart.cvCols,cvFirst,cvSecond,cvSoloCols,Params.triVCol,basisE] <;> ring_nf <;> simp

theorem firstTwo_independent (v:Fin 3→Vec3 K) (h:LinearIndependent K v):
    LinearIndependent K (![v 0,v 1]:Fin 2→Vec3 K):=by
  have he:(![v 0,v 1]:Fin 2→Vec3 K)=v ∘ (![0,1]:Fin 2→Fin 3):=by
    funext j;fin_cases j <;>rfl
  rw [he]
  apply h.comp
  intro i j he;fin_cases i <;>fin_cases j <;>simp at *

theorem bw_axes (C:Chart K) (h:Fin 3):
    C.tape.W (triSlot (bwFirst h))=dyad ((Tcol C.P.a).col h) (C.bwRows h 0) ∧
    C.tape.W (triSlot (bwSecond h))=dyad ((Tcol C.P.a).col h) (C.bwRows h 1) ∧
    C.tape.W (bSlot h)=dyad ((Tcol C.P.a).col h) (C.bwRows h 2):=by
  fin_cases h <;>refine ⟨?_,?_,?_⟩ <;>
    ext i j <;>fin_cases i <;>fin_cases j <;>simp [Chart.tape,Params.triW,Params.triV,Params.triH,Params.triI,Params.triWRow,Params.triVCol,Params.bSoloW,Params.cSoloV,Chart.bwRows,Chart.cvCols,bwFirst,bwSecond,cvFirst,cvSecond,bwSoloRows,cvSoloCols,Matrix.col,Tcol,dyad,basisE,Matrix.vecMulVec_apply]
theorem cv_axes (C:Chart K) (h:Fin 3):
    C.tape.V (triSlot (cvFirst h))=dyad (C.cvCols h 0) (basisE h) ∧
    C.tape.V (triSlot (cvSecond h))=dyad (C.cvCols h 1) (basisE h) ∧
    C.tape.V (cSlot h)=dyad (C.cvCols h 2) (basisE h):=by
  fin_cases h <;>refine ⟨?_,?_,?_⟩ <;>
    ext i j <;>fin_cases i <;>fin_cases j <;>simp [Chart.tape,Params.triW,Params.triV,Params.triH,Params.triI,Params.triWRow,Params.triVCol,Params.bSoloW,Params.cSoloV,Chart.bwRows,Chart.cvCols,bwFirst,bwSecond,cvFirst,cvSecond,bwSoloRows,cvSoloCols,Matrix.col,Tcol,dyad,basisE,Matrix.vecMulVec_apply]

theorem bw_col_ne (C:Chart K) (h:Fin 3):((Tcol C.P.a).col h)≠0:=by
  intro hz
  fin_cases h
  · have he:=congrFun hz (1:Fin 3);simp [Tcol,Matrix.col] at he
  · have he:=congrFun hz (0:Fin 3);simp [Tcol,Matrix.col] at he
  · have he:=congrFun hz (0:Fin 3);simp [Tcol,Matrix.col] at he

theorem cv_row_ne (h:Fin 3):(basisE h:Vec3 K)≠0:=by
  intro hz;have he:=congrFun hz h;simp [basisE] at he

#print axioms bwRows_independent
#print axioms cvCols_independent
#print axioms bw_axes
#print axioms cv_axes
end M3Weighted233
