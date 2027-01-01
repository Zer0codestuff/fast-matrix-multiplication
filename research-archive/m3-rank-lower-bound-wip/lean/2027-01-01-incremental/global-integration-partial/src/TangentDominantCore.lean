import TangentNativeSandwich
import TangentResponseGauge

/-! Exact dominant tangent terminal after the native gauge and
derivative relation are supplied. This is characteristic-free:
the second probe detects all three alternating test dimensions,
including characteristic two. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem tangent_dominant_response_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21)
    (eta theta f g df:Fin 3→K) (heta:eta≠0)
    (hf:dotProduct f eta=0) (hg:dotProduct g eta=0)
    (hft:dotProduct f theta=0) (hgt:dotProduct g theta≠0)
    (a0 a1:K) (hdf:df=a0 • f+a1 • g)
    (E:Submodule K (MatThree K)) (hE:E≤T.physicalE eta)
    (he:4≤Module.finrank K E)
    (P Pinv:MatThree K) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (hSym:∀ C∈E,(Pinv*C).transpose=Pinv*C)
    (lambda delta:I→K) (hlambda:∀ i,lambda i≠0)
    (Kmat:MatThree K)
    (hrel:∀ i,Pinv.mulVec ((T.U i).mulVec eta)=
      lambda i • ((T.V i).transpose.mulVec f))
    (hDer:∀ i,Pinv.mulVec ((T.U i).mulVec theta)=
      delta i • ((T.V i).transpose.mulVec f)+
      lambda i • ((T.V i).transpose.mulVec df)+
      Kmat.mulVec (lambda i • ((T.V i).transpose.mulVec f)))
    (hNoQuad:∀ N:MatThree K,
      (∀ i,frobToDual N (Matrix.vecMulVec ((T.V i).transpose.mulVec f)
        ((T.V i).transpose.mulVec f))=0)→N∈alternatingThreeBank) : False := by
  let L:=frobNormalBank (E.map (leftMatrixLin Pinv))
  let b:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec f
  let c:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec g
  let s:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec df
  let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec theta)
  let gamma:MatThree K→I→K:=fun C=>T.gamma (P*C)
  obtain ⟨R,hR,hL,hfR,hgR⟩:=tangent_coeff_response_budget T h hi eta heta E hE P Pinv hP'
    f g hf hg lambda b c (fun _=>rfl) (fun _=>rfl) hrel
  have hAlt:alternatingThreeBank (K:=K)≤L:=by
    apply tangent_alt_le_normal
    rintro C ⟨D,hD,rfl⟩
    exact hSym D hD
  have hdf0:dotProduct df eta=0:=by
    rw [hdf,add_dotProduct,smul_dotProduct,smul_dotProduct,hf,hg,smul_zero,smul_zero,add_zero]
  have hs:∀ i,s i=a0 • b i+a1 • c i:=by
    intro i
    change (T.V i).transpose.mulVec df=_
    rw [hdf,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  have hbb(C:MatThree K):weightedDyad (gamma C) lambda b b=0:=by
    rw [←weightedDyad_scale_first]
    have hh:=native_gauged_weighted_dyad T h P Pinv hP C eta f
    simp only [hf,zero_smul] at hh
    simp_rw [hrel] at hh
    exact hh
  have hbs(C:MatThree K):weightedDyad (gamma C) lambda b s=0:=by
    rw [←weightedDyad_scale_first]
    have hh:=native_gauged_weighted_dyad T h P Pinv hP C eta df
    simp only [hdf0,zero_smul] at hh
    simp_rw [hrel] at hh
    exact hh
  have hbc(C:MatThree K):weightedDyad (gamma C) lambda b c=0:=by
    rw [←weightedDyad_scale_first]
    have hh:=native_gauged_weighted_dyad T h P Pinv hP C eta g
    simp only [hg,zero_smul] at hh
    simp_rw [hrel] at hh
    exact hh
  have hrb(C:MatThree K):weightedDyad (gamma C) 1 r b=0:=by
    have hh:=native_gauged_weighted_dyad T h P Pinv hP C theta f
    rw [hft,zero_smul] at hh
    exact hh
  have hrc(C:MatThree K):weightedDyad (gamma C) 1 r c=dotProduct g theta • C:=
    native_gauged_weighted_dyad T h P Pinv hP C theta g
  have hgAlt:((tangentCoeffLin lambda b c).domRestrict (alternatingThreeBank (K:=K))).range≤R:=by
    rintro w ⟨N,rfl⟩
    apply hgR
    exact ⟨⟨N.val,hAlt N.property⟩,rfl⟩
  apply tangent_coeff_rank_contradiction L hAlt (Module.finrank K E) hL he R hR lambda hlambda b c
    hNoQuad hfR hgAlt
  intro N hN Q hQ
  exact alternating_tangent_response_separation gamma lambda delta hlambda b c s r Kmat a0 a1
    (dotProduct g theta) hgt hDer hs hbb hbs hbc hrb hrc N Q hN hQ

set_option pp.fullNames true
#print axioms tangent_dominant_response_impossible
end M3Integration
