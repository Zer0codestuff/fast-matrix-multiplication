import OneMiss222Frame
import OneMiss222Setup
import Mathlib.Tactic.Tauto

open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Integration M3High222 M3Weighted233
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem one_miss222_incidence_data {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {F:StationFamilies I ns222} {k d:Nat} (Q:OneMissGraph222 F.graph k d)
    (P:OneMiss222Stations T)
    (hAm:∀i j,i∈P.A j↔labAt (F.label i) (3-k-d)=(![1-Q.a₁,Q.a₁]:Fin 2→Fin 2) j)
    (hBm:∀i j,i∈P.B j↔labAt (F.label i) k=(![Q.b₀,1-Q.b₀]:Fin 2→Fin 2) j)
    (hCm:∀i,i∈P.C↔labAt (F.label i) d=0)
    (hAnn:∀i,oneMissAnn222 F.graph k d (F.label i)=true→wRow T P.r i=0)
    (hOtherHit:(P.C∩P.B 1).Nonempty):Nonempty (OneMiss222Data T):=by
  classical
  let pa:Fin 2→Fin 2:=![1-Q.a₁,Q.a₁]
  let pb:Fin 2→Fin 2:=![Q.b₀,1-Q.b₀]
  have hpaSurj:Function.Surjective pa:=(Finite.injective_iff_surjective).mp (permA222_inj Q.a₁)
  let I₆:=Finset.univ.filter (fun i:I=>oneMissAnn222 F.graph k d (F.label i)=true)
  have hOK (i:I):oneMissLabelOK222 F.graph k d Q.a₁ Q.b₀ (F.label i)=true:=
    List.all_eq_true.mp Q.allOK _ (low_label_in_list222 F i)
  have hIC (i:I):i∈I₆↔oneMissAnn222 F.graph k d (F.label i)=true:=by simp [I₆]
  have hassigned(i:I) (hi:oneMissAnn222 F.graph k d (F.label i)=true):
      assigned ns222 (F.label i)=true:=by
    have hh:=hOK i
    unfold oneMissLabelOK222 at hh
    simp only [Bool.and_eq_true] at hh
    have he:(!oneMissAnn222 F.graph k d (F.label i) || assigned ns222 (F.label i))=true:=by tauto
    simpa [hi] using he
  have h6:I₆.card=6:=(low_count_predicate222 F _ hassigned).trans Q.count6
  let J:=Finset.univ.filter (fun i:I=>oneMissExtra222 F.graph k d Q.a₁ Q.b₀ (F.label i)=true)
  have hJass(i:I) (hi:oneMissExtra222 F.graph k d Q.a₁ Q.b₀ (F.label i)=true):
      assigned ns222 (F.label i)=true:=by
    have hh:=hi
    unfold oneMissExtra222 at hh
    simp only [Bool.and_eq_true] at hh
    have hAnn:oneMissAnn222 F.graph k d (F.label i)=true:=by tauto
    exact hassigned i hAnn
  have hJ2:J.card=2:=(low_count_predicate222 F _ hJass).trans Q.extraCount
  obtain ⟨e,f,hef,hJef⟩:=Finset.card_eq_two.mp hJ2
  have hJdata (i:I) (hi:i∈J):
      i∈I₆\P.B 0 ∧ i∈P.A 1:=by
    have hh:oneMissExtra222 F.graph k d Q.a₁ Q.b₀ (F.label i)=true:=(Finset.mem_filter.mp hi).2
    unfold oneMissExtra222 at hh
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hh
    have hAnn:oneMissAnn222 F.graph k d (F.label i)=true:=by tauto
    have hBne:labAt (F.label i) k≠Q.b₀:=by tauto
    have hAeq:labAt (F.label i) (3-k-d)=Q.a₁:=by tauto
    refine ⟨Finset.mem_sdiff.mpr ⟨(hIC i).mpr hAnn,?_⟩,(hAm i 1).mpr hAeq⟩
    intro hm
    exact hBne ((hBm i 0).mp hm)
  have he:=hJdata e (by rw [hJef];simp)
  have hf:=hJdata f (by rw [hJef];simp)
  obtain ⟨X,hX⟩:=low_actual_label222 F Q.X Q.XKnown
  obtain ⟨z,hz⟩:=low_actual_label222 F Q.z Q.zKnown
  let D:OneMiss222Data T:={
    toOneMiss222Stations:=P,I₆:=I₆
    I₆card:=h6
    I₆zero:=fun i hi=>hAnn i ((hIC i).mp hi)
    missed:=by
      intro i hi
      have hm:labAt (F.label i) k=Q.b₀:=(hBm i 0).mp hi
      apply (hIC i).mpr
      have hh:=hOK i
      unfold oneMissLabelOK222 at hh
      simp only [Bool.and_eq_true] at hh
      have hh':(labAt (F.label i) k  !=  Q.b₀ || oneMissAnn222 F.graph k d (F.label i))=true:=by tauto
      simpa [hm] using hh'
    missDisjoint:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hm:labAt (F.label i) k=Q.b₀:=(hBm i 0).mp hi
      have hc:labAt (F.label i) d=0:=(hCm i).mp hj
      have hh:=hOK i
      unfold oneMissLabelOK222 at hh
      simp only [Bool.and_eq_true] at hh
      have h':(labAt (F.label i) k  !=  Q.b₀ || labAt (F.label i) d  !=  0)=true:=by tauto
      simp [hm,hc] at h'
    otherHit:=hOtherHit
    missA1:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hm:labAt (F.label i) k=Q.b₀:=(hBm i 0).mp hi
      have ha:labAt (F.label i) (3-k-d)=Q.a₁:=(hAm i 1).mp hj
      have hh:=hOK i
      unfold oneMissLabelOK222 at hh
      simp only [Bool.and_eq_true] at hh
      have h':(labAt (F.label i) (3-k-d) != Q.a₁ || labAt (F.label i) k  !=  Q.b₀)=true:=by tauto
      simp [hm,ha] at h'
    extras:=by
      intro i hi
      have hp:oneMissAnn222 F.graph k d (F.label i)=true:=(hIC i).mp (Finset.mem_sdiff.mp hi).1
      have hm:labAt (F.label i) k≠Q.b₀:=fun hh=>(Finset.mem_sdiff.mp hi).2 ((hBm i 0).mpr hh)
      have hh:=hOK i
      unfold oneMissLabelOK222 at hh
      simp only [Bool.and_eq_true] at hh
      have h':(!oneMissAnn222 F.graph k d (F.label i) || labAt (F.label i) k  ==  Q.b₀ || 
         labAt (F.label i) (3-k-d) == 0 || labAt (F.label i) (3-k-d) == 1)=true:=by tauto
      have hh':labAt (F.label i) (3-k-d)=0∨labAt (F.label i) (3-k-d)=1:=by simpa [hp,hm] using h'
      have hl:labAt (F.label i) (3-k-d)<2:=by omega
      obtain ⟨j,hj⟩:=hpaSurj ⟨_,hl⟩
      have hm':i∈P.A j:=(hAm i j).mpr (congrArg Fin.val hj).symm
      fin_cases j
      · exact Or.inl hm'
      · exact Or.inr hm'
    e:=e,f:=f,efNe:=hef,ePlane:=he.1,fPlane:=hf.1,eA1:=he.2,fA1:=hf.2
    X:=X,Xold:=(hCm X).mpr (by rw [hX];exact Q.Xold)
    XnotA0:=by
      intro hh
      have hh':labAt (F.label X) (3-k-d)=pa 0:=(hAm X 0).mp hh
      rw [hX,Q.XnotA] at hh'
      have hlt:(pa 0).val<2:=(pa 0).isLt
      omega
    XnotA1:=by
      intro hh
      have hh':labAt (F.label X) (3-k-d)=pa 1:=(hAm X 1).mp hh
      rw [hX,Q.XnotA] at hh'
      have hlt:(pa 1).val<2:=(pa 1).isLt
      omega
    Ameet:=by
      intro j
      fin_cases j
      · exact ⟨z,Finset.mem_inter.mpr ⟨(hAm z 0).mpr (by rw [hz];exact Q.zPlane.2),
          (hIC z).mpr (by rw [hz];exact Q.zPlane.1)⟩⟩
      · exact ⟨e,Finset.mem_inter.mpr ⟨he.2,(Finset.mem_sdiff.mp he.1).1⟩⟩ }
  exact ⟨D⟩

#print axioms one_miss222_incidence_data
end M3Single222
