import RegularI5BinaryFullProbe
import RegularSelectedCommonRow
/-! In the semisimple chart, a singular binary response pencil for
a nonzero selected word cannot have a common input kernel because
the genuine partial response is injective. Its common output line
is then a physical line in the binary plane, with the whole row
plane ann eta occurring in its responses. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem semi_binary_lift_data (x:Fin 2→K):
    binaryInputLift semiAxes x 0=x 0∧binaryInputLift semiAxes x 1=x 1∧binaryInputLift semiAxes x 2=0:=by
  simp [binaryInputLift,semiAxes,unitVec,Pi.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem semi_binary_lift_surj (u:Fin 3→K) (hu:u 2=0):
    binaryInputLift semiAxes ![u 0,u 1]=u:=by
  funext p
  fin_cases p
  · exact (semi_binary_lift_data ![u 0,u 1]).1
  · exact (semi_binary_lift_data ![u 0,u 1]).2.1
  · exact (semi_binary_lift_data ![u 0,u 1]).2.2.trans hu.symm

theorem semi_singular_binary_common_image
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hInj:Function.Injective (PartialRepInU T eta G hB w))
    (hRow:∀ u:Fin 3→K,u 2=0→Matrix.vecMul (unitVec 2) (PartialRep T eta G hB u w).val=0)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w semiAxes theta).det=0):
    ∃ b:Fin 3→K,b≠0∧b 2=0∧∀ u:Fin 3→K,u 2=0→(PartialRep T eta G hB u w).val∈pointBank b:=by
  rcases binary_singular_pencil_alternative (binaryResponseAt T eta G hB w semiAxes) hdet with ⟨H,hH,hLine⟩|⟨x,hx,hNull⟩
  · have hNonzero:H≠⊥:=by
      intro hbot
      let x:Fin 2→K:=![1,0]
      let u:=binaryInputLift semiAxes x
      have hu0:u≠0:=by intro he;have hh:=congrFun he 0;simpa [u,x,semi_binary_lift_data] using hh
      have hu2:u 2=0:=(semi_binary_lift_data x).2.2
      have hB0:(PartialRep T eta G hB u w).val=0:=by
        ext p q
        have hProbe:(binaryResponseAt T eta G hB w semiAxes (unitVec q)).mulVec x∈H:=
          hLine (unitVec q) ⟨x,rfl⟩
        rw [hbot,Submodule.mem_bot] at hProbe
        have h0:=congrFun hProbe 0
        have h1:=congrFun hProbe 1
        rw [binaryInputLift_response] at h0 h1
        fin_cases p
        · simpa [u,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h0
        · simpa [u,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h1
        · have hh:=congrFun (hRow u hu2) q
          simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using hh
      exact hu0 (hInj (by apply Subtype.ext;change (PartialRep T eta G hB u w).val=(PartialRepInU T eta G hB w 0).val;rw [hB0];change (0:Matrix (Fin 3) (Fin 3) K)=(PartialRepInU T eta G hB w 0).val;rw [map_zero];rfl))
    obtain ⟨b,hb,hb0⟩:=(Submodule.ne_bot_iff _).mp hNonzero
    have hEq:K∙b=H:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hb) (by rw [finrank_span_singleton hb0];exact hH)
    let b' :=binaryInputLift semiAxes b
    have hb'0:b'≠0:=by
      intro he;apply hb0;funext p;fin_cases p
      · exact (semi_binary_lift_data b).1.symm.trans (congrFun he 0)
      · exact (semi_binary_lift_data b).2.1.symm.trans (congrFun he 1)
    refine ⟨b',hb'0,(semi_binary_lift_data b).2.2,fun u hu q=>?_⟩
    let x:Fin 2→K:=![u 0,u 1]
    have hx:binaryInputLift semiAxes x=u:=semi_binary_lift_surj u hu
    have hMem:(binaryResponseAt T eta G hB w semiAxes (unitVec q)).mulVec x∈K∙b:=hEq.symm ▸ hLine (unitVec q) ⟨x,rfl⟩
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hMem
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    funext p
    have h0:=congrFun hc 0
    have h1:=congrFun hc 1
    rw [binaryInputLift_response,hx] at h0 h1
    fin_cases p
    · change c*(binaryInputLift semiAxes b) 0=(PartialRep T eta G hB u w).val 0 q
      rw [(semi_binary_lift_data b).1]
      simpa [semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply,Pi.smul_apply,smul_eq_mul] using h0
    · change c*(binaryInputLift semiAxes b) 1=(PartialRep T eta G hB u w).val 1 q
      rw [(semi_binary_lift_data b).2.1]
      simpa [semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply,Pi.smul_apply,smul_eq_mul] using h1
    · have hq:=congrFun (hRow u hu) q
      simp [b',semi_binary_lift_data,Pi.smul_apply]
      simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using hq.symm
  · exfalso
    let u:=binaryInputLift semiAxes x
    have hu0:u≠0:=by
      intro he;apply hx;funext p;fin_cases p
      · exact (semi_binary_lift_data x).1.symm.trans (congrFun he 0)
      · exact (semi_binary_lift_data x).2.1.symm.trans (congrFun he 1)
    have hu2:u 2=0:=(semi_binary_lift_data x).2.2
    have hB0:(PartialRep T eta G hB u w).val=0:=by
      ext p q
      have h0:=congrFun (hNull (unitVec q)) 0
      have h1:=congrFun (hNull (unitVec q)) 1
      rw [binaryInputLift_response] at h0 h1
      fin_cases p
      · simpa [u,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h0
      · simpa [u,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h1
      · have hh:=congrFun (hRow u hu2) q
        simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using hh
    exact hu0 (hInj (by apply Subtype.ext;change (PartialRep T eta G hB u w).val=(PartialRepInU T eta G hB w 0).val;rw [hB0];change (0:Matrix (Fin 3) (Fin 3) K)=(PartialRepInU T eta G hB w 0).val;rw [map_zero];rfl))

#print axioms semi_singular_binary_common_image
end M3Atoms
