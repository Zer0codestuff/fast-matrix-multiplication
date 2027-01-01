import RegularBinaryRankOne
/-! A semisimple partial response cannot have a common binary image
line.  Native compatibility and two independent row responses
force a nonzero binary contraction to vanish on the entire
first physical bank, contradicting the full Sym2 block. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_common_image_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hi:Function.Injective (PartialRepInU T eta G hB w))
    (a x:Fin 3→K) (ha:a≠0) (ha2:a 2=0) (hx:x≠0) (hx2:x 2=0)
    (hc:PartialCompatModulo h eta G hB a)
    (hb0:(PartialRep T eta G hB (unitVec 0) w).val∈pointBank x)
    (hb1:(PartialRep T eta G hB (unitVec 1) w).val∈pointBank x) : False:=by
  obtain ⟨r0,hr0⟩:=pointBank_outer_exists x _ hb0
  obtain ⟨r1,hr1⟩:=pointBank_outer_exists x _ hb1
  let F:=((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w)
  have hFi:Function.Injective F:=Subtype.val_injective.comp hi
  have h0:F (unitVec 0)=Matrix.vecMulVec x r0:=hr0
  have h1:F (unitVec 1)=Matrix.vecMulVec x r1:=hr1
  have hr0n:r0≠0:=by
    intro h0z
    apply unitVec_nonzero (K:=K) 0
    apply hFi
    rw [h0,map_zero,h0z,Matrix.vecMulVec_zero]
  have hr1p:r1∉K∙r0:=by
    intro hs
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hs
    have he:unitVec (K:=K) 1=t•unitVec 0:=by
      apply hFi
      rw [h1,map_smul,h0,←ht,Matrix.vecMulVec_smul]
    have hh:=congrFun he 1
    simp [unitVec,Pi.single_apply] at hh
  let p:Fin 3→K:=![-a 1,a 0,0]
  have hp:p≠0:=by
    intro hz;apply ha;funext i;fin_cases i
    · have h:=congrFun hz 1;simpa [p] using h
    · have h:=congrFun hz 0;simpa [p] using h
    · exact ha2
  have hp2:p 2=0:=rfl
  have hpa:dotProduct p a=0:=by simp [p,dotProduct,Fin.sum_univ_three,ha2];ring
  let L:Matrix (Fin 3) (Fin 3) K→ₗ[K]K:=(dotLin p).comp (rightApply (S:=Fin 3) x)
  have hC (d:T.conductorD eta) (u:Fin 3→K):h.firstRepLin eta d u∈L.ker:=by
    have hh:=hc d w (unitVec 0) (unitVec 1) p hpa
    rw [hr0,hr1,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec] at hh
    have hcoeff0:L (h.firstRepLin eta d (unitVec 0))=0:=by
      obtain ⟨p0,p1,hp00,hp01,hp10,hp11⟩:=dual_probes_of_nonprop r0 r1 hr0n hr1p
      have he:=congrArg (dotProduct p1) hh
      rw [dotProduct_smul,dotProduct_smul,hp11,hp10] at he
      simp only [smul_eq_mul,mul_one,mul_zero,smul_zero] at he
      exact he
    have hcoeff1:L (h.firstRepLin eta d (unitVec 1))=0:=by
      obtain ⟨p0,p1,hp00,hp01,hp10,hp11⟩:=dual_probes_of_nonprop r0 r1 hr0n hr1p
      have he:=congrArg (dotProduct p0) hh
      rw [dotProduct_smul,dotProduct_smul,hp01,hp00] at he
      simp only [smul_eq_mul,mul_one,mul_zero,smul_zero] at he
      exact he.symm
    have hcoeff2:L (h.firstRepLin eta d (unitVec 2))=0:=by
      change dotProduct p ((h.firstRepLin eta d (unitVec 2)).mulVec x)=0
      rw [Matrix.dotProduct_mulVec]
      have hz:Matrix.vecMul p (h.firstRepLin eta d (unitVec 2))=0:=by
        funext q
        change ∑ i,p i*h.firstRepLin eta d (unitVec 2) i q=0
        have h00:=c.semi_special_firstrep heta d 0 q
        have h11:=c.semi_special_firstrep heta d 1 q
        simp at h00 h11
        rw [Fin.sum_univ_three,h00,h11]
        simp [p]
      rw [hz,zero_dotProduct]
    apply LinearMap.mem_ker.mpr
    have hh:u=∑ j,u j•unitVec j:=by funext j;simp [unitVec,Pi.single_apply]
    rw [hh,map_sum,map_sum,Fin.sum_univ_three]
    simp only [map_smul,hcoeff0,hcoeff1,hcoeff2,smul_zero,add_zero]
  have hE:=physicalE_le_of_firstRep_mem h eta L.ker hC
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hx
  have hj2:j≠2:=fun he=>hj (he.symm ▸ hx2)
  have hr2:unitVec (K:=K) j 2=0:=by simp [unitVec,Pi.single_apply,Ne.symm hj2]
  obtain ⟨C,hC,hpC⟩:=semi_bank_row_surjective p (unitVec j) hp hp2 hr2
  have hphys:C∈T.physicalE eta:=(c.semi_full_physical_bank heta he).symm ▸ hC
  have hz:=LinearMap.mem_ker.mp (hE hphys)
  change dotProduct p (C.mulVec x)=0 at hz
  rw [Matrix.dotProduct_mulVec,hpC] at hz
  exact hj (by simpa [unitVec,dotProduct_single_one] using hz)

#print axioms RegularResponseRows.semi_common_image_impossible
end M3Atoms
