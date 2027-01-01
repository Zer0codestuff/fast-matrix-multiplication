import RegularSemiCommonImage
import RegularStationBinaryResponse
/-! Turn the identically singular binary response pencil into a
native contradiction in the semisimple gauge, by zero-free input
injection or the compatibility argument for its common image. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def semiAxes:Fin 2→Fin 3:=![0,1]
def binaryEmbed (v:Fin 2→K):Fin 3→K:=![v 0,v 1,0]

theorem binaryEmbed_nz (v:Fin 2→K) (hv:v≠0):binaryEmbed v≠0:=by
  intro h;apply hv;funext i;fin_cases i
  · have hh:=congrFun h 0;exact hh
  · have hh:=congrFun h 1;exact hh

theorem semi_binary_response_mulVec
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (theta:Fin 3→K) (u:Fin 2→K) (p:Fin 2) :
    ((binaryResponseAt T eta G hB w semiAxes theta).mulVec u) p=
      ((PartialRep T eta G hB (binaryEmbed u) w).val.mulVec theta) (semiAxes p):=by
  have he:binaryEmbed u=u 0•unitVec 0+u 1•unitVec 1:=by funext j;fin_cases j <;> simp [binaryEmbed,unitVec,Pi.single_apply]
  let F:=((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w)
  change _=((F (binaryEmbed u)).mulVec theta) (semiAxes p)
  rw [he,map_add,map_smul,map_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  change ∑ q,((PartialRep T eta G hB (unitVec (semiAxes q)) w).val.mulVec theta) (semiAxes p)*u q=_
  simp [Fin.sum_univ_two,semiAxes,F,PartialRepInU,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem RegularResponseRows.semi_binary_response_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hi:Function.Injective (PartialRepInU T eta G hB w))
    (a:Fin 3→K) (ha:a≠0) (ha2:a 2=0) (hc:PartialCompatModulo h eta G hB a)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w semiAxes theta).det=0): False:=by
  classical
  let F:=binaryResponseAt T eta G hB w semiAxes
  have hrow(u:Fin 2→K):Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (binaryEmbed u) w).val=0:=by
    let L:=(rowApply (unitVec 2)).comp (((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w))
    have heu:binaryEmbed u=u 0•unitVec 0+u 1•unitVec 1:=by funext j;fin_cases j <;> simp [binaryEmbed,unitVec,Pi.single_apply]
    change L (binaryEmbed u)=0
    rw [heu,map_add,map_smul,map_smul]
    change u 0•Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec 0) w).val+
      u 1•Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec 1) w).val=0
    rw [c.semi_partial_rowtwo_zero_of_compat heta he G hB a ha2 hc w 0 (by decide),
      c.semi_partial_rowtwo_zero_of_compat heta he G hB a ha2 hc w 1 (by decide),smul_zero,smul_zero,zero_add]
  have hNoKer (u:Fin 2→K) (hu:u≠0) (hz:∀ theta,(F theta).mulVec u=0):False:=by
    apply binaryEmbed_nz u hu
    apply hi
    apply Subtype.ext
    rw [map_zero]
    change (PartialRep T eta G hB (binaryEmbed u) w).val=0
    ext p q
    have heq:=congrFun (hrow u) q
    fin_cases p
    · have h0:=congrFun (hz (unitVec q)) 0
      rw [semi_binary_response_mulVec] at h0
      simpa [semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h0
    · have h1:=congrFun (hz (unitVec q)) 1
      rw [semi_binary_response_mulVec] at h1
      simpa [semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h1
    · simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using heq
  rcases binary_singular_pencil_alternative F hdet with h|h
  · obtain ⟨H,hH,hspan⟩:=h
    have hH0:H≠⊥:=by
      intro hz
      apply hNoKer ![1,0] (by intro h;have hh:=congrFun h 0;simpa using hh)
      intro theta
      have hh:(F theta).mulVec ![1,0]∈H:=hspan theta ⟨_,rfl⟩
      rwa [hz,Submodule.mem_bot] at hh
    obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hH0
    have hEq:K∙x=H:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (by rwa [finrank_span_singleton hx0])
    have hpoint(j:Fin 2):(PartialRep T eta G hB (unitVec (semiAxes j)) w).val∈pointBank (binaryEmbed x):=by
      intro q
      let theta:=unitVec (K:=K) q
      let u:Fin 2→K:=Pi.single j 1
      have hEmb:binaryEmbed u=unitVec (semiAxes j):=by funext p;fin_cases j <;> fin_cases p <;> simp [u,binaryEmbed,semiAxes,unitVec,Pi.single_apply]
      have hm:(F theta).mulVec u∈H:=hspan theta ⟨u,rfl⟩
      rw [←hEq] at hm
      obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hm
      refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
      funext p
      have h0:=congrFun ht 0
      have h1:=congrFun ht 1
      rw [semi_binary_response_mulVec,hEmb] at h0 h1
      have h2:=congrFun (hrow u) q
      rw [hEmb] at h2
      fin_cases p
      · simpa [binaryEmbed,theta,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h0
      · simpa [binaryEmbed,theta,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply] using h1
      · simpa [binaryEmbed,unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using h2.symm
    exact c.semi_common_image_impossible heta he G hB w hi a (binaryEmbed x) ha ha2 (binaryEmbed_nz x hx0) rfl hc (hpoint 0) (hpoint 1)
  · obtain ⟨u,hu,hker⟩:=h
    exact hNoKer u hu hker

#print axioms RegularResponseRows.semi_binary_response_impossible
end M3Atoms
