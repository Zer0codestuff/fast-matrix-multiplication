import StationMaskCoordinates
import CriticalCubicPhysical

/-! Native conductor reciprocity gives the *physical* Hankel rows
of the four cubic tests, with the same mask chart chosen before
examining the station's coupled coordinates. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def cubicFirstRow (u:Fin 3→Fin 3→K) (C:Fin 4→MatThree K) (j:Fin 4) (q:Fin 3):Fin 3→K:=
  Matrix.vecMul (u q) (C j)

def hankelCubicRowIndex (j:Fin 4) (q:Fin 3):Fin 6:=⟨j.val+q.val,by omega⟩

theorem cubic_row_hankel_of_overlapping_symmetry
    (R:Fin 4→Fin 3→Fin 3→K)
    (h0:∀ i j:Fin 3,R i.castSucc j=R j.castSucc i)
    (h1:∀ i j:Fin 3,R i.succ j=R j.succ i) :
    ∃ r:Fin 6→Fin 3→K,∀ j q,R j q=r (hankelCubicRowIndex j q) := by
  let r:Fin 6→Fin 3→K:=![R 0 0,R 0 1,R 0 2,R 1 2,R 2 2,R 3 2]
  have h10:R 1 0=R 0 1:=h0 1 0
  have h20:R 2 0=R 0 2:=h0 2 0
  have h11:R 1 1=R 0 2:=(h1 0 1).trans h20
  have h21:R 2 1=R 1 2:=h0 2 1
  have h30:R 3 0=R 1 2:=h1 2 0
  have h31:R 3 1=R 2 2:=h1 2 1
  refine ⟨r,?_⟩
  intro j q
  fin_cases j <;> fin_cases q <;> simp [r,hankelCubicRowIndex,h10,h20,h11,h21,h30,h31]

theorem native_cubic_hankel_from_mask_chain
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0)
    (d0 d1:I→K) (hd0D:d0∈T.conductorD eta) (hd1D:d1∈T.conductorD eta)
    (m0 m1 m2:T.maskSpace eta) (hspan:K∙m0⊔K∙m1⊔K∙m2=⊤)
    (h0:∀ i,d0 i*m0.val i+d1 i*m1.val i=0)
    (h1:∀ i,d0 i*m1.val i+d1 i*m2.val i=0)
    (hE:Module.finrank K (productSpan (T.maskSpace eta) (Submodule.span K {d0,d1}))=4)
    (u:Fin 3→Fin 3→K) (hu:∀ j,T.maskLin eta (u j)=![m0.val,-m1.val,m2.val] j) :
    ∃ (C:Fin 4→MatThree K) (r:Fin 6→Fin 3→K),
      LinearIndependent K C∧
      (∀ j,T.gamma (C j)=criticalCubicWords (T.maskSpace eta) d0 d1 m0 m1 m2 j)∧
      (∀ j,C j∈T.physicalE eta)∧
      ∀ j q,cubicFirstRow u C j q=r (hankelCubicRowIndex j q) := by
  obtain ⟨D0,hD0⟩:=T.exists_conductor_rep eta d0 hd0D
  obtain ⟨D1,hD1⟩:=T.exists_conductor_rep eta d1 hd1D
  let C:Fin 4→MatThree K:=![D1 (u 0),D1 (u 1),D1 (u 2),D0 (u 2)]
  have hh0:d0*m0.val= -(d1*m1.val):=by funext i;exact eq_neg_of_add_eq_zero_left (h0 i)
  have hh1:-(d0*m1.val)=d1*m2.val:=by
    funext i
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left (h1 i))
  have hCd1(j:Fin 3):C j.castSucc=D1 (u j):=by fin_cases j <;> rfl
  have hCd0(j:Fin 3):C j.succ=D0 (u j) := by
    apply h.gammaLin_injective
    funext i
    fin_cases j
    · change T.gamma (D1 (u 1)) i=T.gamma (D0 (u 0)) i
      rw [hD1,hD0,hu,hu]
      have hh:=congrFun hh0 i
      change d0 i*m0.val i= -(d1 i*m1.val i) at hh
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.neg_apply]
      linear_combination -hh
    · change T.gamma (D1 (u 2)) i=T.gamma (D0 (u 1)) i
      rw [hD1,hD0,hu,hu]
      have hh:=congrFun hh1 i
      change -(d0 i*m1.val i)=d1 i*m2.val i at hh
      change m2.val i*d1 i=-(m1.val i)*d0 i
      linear_combination -hh
    · rfl
  let b:=criticalCubicWords (T.maskSpace eta) d0 d1 m0 m1 m2
  have hb:∀ j,T.gamma (C j)=b j := by
    intro j
    funext i
    fin_cases j
    · change T.gamma (D1 (u 0)) i=(d1*m0.val) i
      rw [hD1,hu]
      simp [mul_comm]
    · change T.gamma (D1 (u 1)) i=(-(d1*m1.val)) i
      rw [hD1,hu]
      simp [mul_comm]
    · change T.gamma (D1 (u 2)) i=(d1*m2.val) i
      rw [hD1,hu]
      simp [mul_comm]
    · change T.gamma (D0 (u 2)) i=(d0*m2.val) i
      rw [hD0,hu]
      simp [mul_comm]
  have hBspan:Submodule.span K (Set.range b)=productSpan (T.maskSpace eta) (Submodule.span K {d0,d1}):=
    criticalCubicWords_span _ d0 d1 m0 m1 m2 hspan h0 h1
  have hBLI:LinearIndependent K b:=by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 4)=Module.finrank K (Submodule.span K (Set.range b))
    rw [hBspan,hE,Fintype.card_fin]
  have hCI:LinearIndependent K C := by
    rw [Fintype.linearIndependent_iff] at hBLI ⊢
    intro x hx j
    have hh:=congrArg T.gammaLin hx
    simp only [map_sum,map_smul,map_zero,MatrixTape.gammaLin_apply,hb] at hh
    exact hBLI x hh j
  have hd:Submodule.span K {d0,d1}≤T.conductorD eta := by
    apply Submodule.span_le.mpr
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl|hd
    · exact hd0D
    · rw [Set.mem_singleton_iff.mp hd];exact hd1D
  have hCm:∀ j,C j∈T.physicalE eta:=by
    intro j
    change T.gamma (C j)∈T.conductorE eta
    rw [hb]
    exact productSpan_mono_right' hd (hBspan ▸ Submodule.subset_span ⟨j,rfl⟩)
  have hSym1:∀ i j:Fin 3,cubicFirstRow u C i.castSucc j=cubicFirstRow u C j.castSucc i := by
    intro i j
    rw [cubicFirstRow,cubicFirstRow,hCd1,hCd1]
    exact h.conductor_reciprocity eta heta d1 D1 hD1 (u i) (u j)
  have hSym0:∀ i j:Fin 3,cubicFirstRow u C i.succ j=cubicFirstRow u C j.succ i := by
    intro i j
    rw [cubicFirstRow,cubicFirstRow,hCd0,hCd0]
    exact h.conductor_reciprocity eta heta d0 D0 hD0 (u i) (u j)
  obtain ⟨r,hr⟩:=cubic_row_hankel_of_overlapping_symmetry (cubicFirstRow u C) hSym1 hSym0
  exact ⟨C,r,hCI,hb,hCm,hr⟩

set_option pp.fullNames true
#print axioms cubic_row_hankel_of_overlapping_symmetry
#print axioms native_cubic_hankel_from_mask_chain
end M3Integration
