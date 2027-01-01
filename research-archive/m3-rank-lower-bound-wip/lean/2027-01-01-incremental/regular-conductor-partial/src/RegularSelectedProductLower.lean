import RegularSelectedFrame
/-! Selected low partial conductor product dimension≥5 without
full compatibility modulo any omitted station. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_selected_product_at_least_five
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta : eta≠0) (hI : Fintype.card I=21)
    (he : Module.finrank K (T.conductorE eta)=4)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hB : Function.Injective (partialBetaLin T (regularOutside T eta (unitVec 2))))
    (hzero : ∀ (w:partialSecondConductor T eta (regularOutside T eta (unitVec 2))) i,
       i∉regularOutside T eta (unitVec 2)→
       T.beta (PartialRep T eta (regularOutside T eta (unitVec 2)) hB (unitVec 2) w).val i=0)
    (hfree : let G := regularOutside T eta (unitVec 2)
      ∀ m∈partialMaskBank T eta G,∀ w∈partialSecondConductor T eta G,m≠0→w≠0→m*w≠0) :
    let G := regularOutside T eta (unitVec 2)
    5≤Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G)) := by
  classical
  let G := regularOutside T eta (unitVec 2)
  change 5≤Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))
  by_contra! hq
  let w : partialSecondConductor T eta G :=
    ⟨regularRatioWord T eta (unitVec 2) (unitVec 2) c.f,c.semi_partial_multiplier heta hI he hnz⟩
  let z0 : partialSecondConductor T eta G := ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩
  have hpoint : (PartialRep T eta G hB (unitVec 2) w).val=Matrix.vecMulVec (unitVec 2) c.f := by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T eta (unitVec 2) (unitVec 2) c.f i).symm
  have hnew : (PartialRep T eta G hB (unitVec 2) w).val∉(originalPartialMap h eta z).range := by
    rw [hpoint]
    exact c.semi_point_response_new
  have hsat := partial_response_four_saturation h eta z G hB c.semi_original_injective w (unitVec 2) hnew (by omega)
  let H := (dotLin (unitVec (K:=K) 2)).ker
  let BF := (rightApply (S:=Fin 3) eta).ker.subtype.comp (PartialRepInU T eta G hB w)
  have hH : Module.finrank K H=2 := dotLin_kernel_finrank_two _ (unitVec_nonzero 2)
  have hH2 (u : H) : u.val 2=0 := by
    have hh := LinearMap.mem_ker.mp u.property
    change dotProduct (unitVec 2) u.val=0 at hh
    simpa [unitVec,dotProduct_single_one] using hh
  have hm0:∀ i∉G,T.maskLin eta (unitVec 2) i=0:=by
    intro i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hrow (u : H) : Matrix.vecMul (unitVec 2) (BF u.val)=0 := by
    change Matrix.vecMul (unitVec 2) (PartialRep T eta G hB u.val w).val=0
    rw [c.semi_special_compat_rowtwo heta he G hB w c.f hpoint hm0 (hzero w),hH2,zero_smul]
  let L := (rightApply (S:=Fin 3) c.theta0).comp BF
  let A : H→ₗ[K]H := (L.domRestrict H).codRestrict H (fun u=>by
    apply LinearMap.mem_ker.mpr
    change dotProduct (unitVec 2) ((BF u.val).mulVec c.theta0)=0
    rw [Matrix.dotProduct_mulVec,hrow u,zero_dotProduct])
  letI : Nontrivial H := Module.finrank_pos_iff.mp (show 0<Module.finrank K H from by omega)
  obtain ⟨lam,hlam⟩ := Module.End.exists_eigenvalue A
  let D := A-lam•1
  have hker : D.ker≠⊥ := by simpa only [D,Module.End.hasEigenvalue_iff,Module.End.eigenspace_def] using hlam
  obtain ⟨u,hu,hu0⟩ := (Submodule.ne_bot_iff _).mp hker
  have heg : A u=lam•u := by
    have hh := LinearMap.mem_ker.mp hu
    change A u-lam•u=0 at hh
    exact sub_eq_zero.mp hh
  have huv : u.val≠0 := by
    intro hx;apply hu0;exact Subtype.ext hx
  have hm := partialResponse_mem T eta G hB u.val w
  rw [hsat] at hm
  obtain ⟨X,hX,Y,hY,heq⟩ := Submodule.mem_sup.mp hm
  obtain ⟨v,rfl⟩ := hX
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hY
  have hprobe0 := congrArg (fun B : Matrix (Fin 3) (Fin 3) K=>B.mulVec c.theta0) heq
  have hprobe1 := congrArg (fun B : Matrix (Fin 3) (Fin 3) K=>B.mulVec c.theta1) heq
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,c.original_probe_zero,hpoint,
    Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul] at hprobe0
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,c.original_probe_one,hpoint,
    Matrix.vecMulVec_mulVec,c.hf1,op_smul_eq_smul,zero_smul,smul_zero,add_zero] at hprobe1
  have hz0 : ((PartialRep T eta G hB u.val w).val.mulVec c.theta0) 2=0 := by
    have hh := congrArg (fun b : Fin 3→K=>dotProduct b c.theta0) (hrow u)
    rw [←Matrix.dotProduct_mulVec,zero_dotProduct] at hh
    simpa [BF,PartialRepInU,unitVec,dotProduct_single_one] using hh
  have hz1 : ((PartialRep T eta G hB u.val w).val.mulVec c.theta1) 2=0 := by
    have hh := congrArg (fun b : Fin 3→K=>dotProduct b c.theta1) (hrow u)
    rw [←Matrix.dotProduct_mulVec,zero_dotProduct] at hh
    simpa [BF,PartialRepInU,unitVec,dotProduct_single_one] using hh
  have ht : t=0 := by
    have hh := congrFun hprobe0 2
    rw [Pi.add_apply,regularSemiPlane_mulVec_two,hz0] at hh
    simpa [unitVec] using hh
  have hv : v 2=0 := by
    have hh := congrFun hprobe1 2
    rw [rankOneDiagonalUnit_mulVec,hz1] at hh
    simpa [unitVec] using hh
  have hv' : v=lam•u.val := by
    rw [ht,zero_smul,add_zero,regularSemiPlane_mulVec_of_two_zero v hv] at hprobe0
    have hh := congrArg (fun v : H=>v.val) heg
    change ((PartialRep T eta G hB u.val w).val.mulVec c.theta0)=lam•u.val at hh
    exact hprobe0.trans hh
  have hphys : (PartialRep T eta G hB u.val w).val=lam•(PartialRep T eta G hB u.val z0).val := by
    rw [ht,zero_smul,add_zero,hv',map_smul,originalPartialMap_apply] at heq
    rw [partialRep_restrict_original_word]
    exact heq.symm
  let w' := w-lam•z0
  have hw' : w'.val≠0 := by
    intro hz
    have hwe : w=lam•z0 := sub_eq_zero.mp (Subtype.ext hz : w'=0)
    apply hnew
    refine ⟨lam•unitVec 2,?_⟩
    rw [hwe,map_smul,map_smul,originalPartialMap_apply]
    change lam•(h.secondRep eta (unitVec 2) z).val=lam•(PartialRep T eta G hB (unitVec 2) z0).val
    rw [show (PartialRep T eta G hB (unitVec 2) z0).val=(h.secondRep eta (unitVec 2) z).val from partialRep_restrict_original_word h eta G hB _ z]
  have hz : (PartialRep T eta G hB u.val w').val=0 := by
    change (PartialRep T eta G hB u.val (w-lam•z0)).val=0
    rw [map_sub,map_smul]
    change (PartialRep T eta G hB u.val w).val-lam•(PartialRep T eta G hB u.val z0).val=0
    rw [hphys,sub_self]
  let m := supportRestrict G (T.maskLin eta u.val)
  have hm0 : m≠0 := by
    intro hz
    have hh := partialBetaLin_rep T eta G hB u.val z0
    change partialBetaLin T G (PartialRep T eta G hB u.val z0).val=m*z0.val at hh
    rw [hz,zero_mul,partialRep_restrict_original_word] at hh
    have hz0 := hB (hh.trans (partialBetaLin T G).map_zero.symm)
    apply huv
    have hx : originalPartialMap h eta z u.val=originalPartialMap h eta z 0 := by
      rw [originalPartialMap_apply,map_zero]
      exact hz0
    exact c.semi_original_injective hx
  have hprod := partialBetaLin_rep T eta G hB u.val w'
  rw [hz,map_zero] at hprod
  exact hfree m ⟨T.maskLin eta u.val,⟨u.val,rfl⟩,rfl⟩ w'.val w'.property hm0 hw' hprod.symm

theorem RegularResponseRows.jordan_selected_product_at_least_five
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta : eta≠0) (hI : Fintype.card I=21)
    (he : Module.finrank K (T.conductorE eta)=4)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hB : Function.Injective (partialBetaLin T (regularOutside T eta (unitVec 0))))
    (hzero : ∀ (w:partialSecondConductor T eta (regularOutside T eta (unitVec 0))) i,
       i∉regularOutside T eta (unitVec 0)→
       T.beta (PartialRep T eta (regularOutside T eta (unitVec 0)) hB (unitVec 0) w).val i=0) :
    let G := regularOutside T eta (unitVec 0)
    5≤Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G)) := by
  classical
  let G := regularOutside T eta (unitVec 0)
  change 5≤Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))
  by_contra! hq
  let w : partialSecondConductor T eta G :=
    ⟨regularRatioWord T eta (unitVec 0) (unitVec 0) c.g,c.jordan_partial_multiplier heta hI he hnz⟩
  have hpoint : (PartialRep T eta G hB (unitVec 0) w).val=Matrix.vecMulVec (unitVec 0) c.g := by
    apply partialRep_eq_of_beta_on_G
    intro i
    exact (regularRatioWord_weight T eta (unitVec 0) (unitVec 0) c.g i).symm
  have hnew : (PartialRep T eta G hB (unitVec 0) w).val∉(originalPartialMap h eta z).range := by
    rw [hpoint]
    exact c.jordan_point_response_new
  have hsat := partial_response_four_saturation h eta z G hB c.jordan_original_injective w (unitVec 0) hnew (by omega)
  have hwmem := partialResponse_mem T eta G hB (unitVec 1) w
  rw [hsat] at hwmem
  obtain ⟨A,hA,B,hB',heq⟩ := Submodule.mem_sup.mp hwmem
  obtain ⟨v,rfl⟩ := hA
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hB'
  have hprobe := congrArg (fun C : Matrix (Fin 3) (Fin 3) K=>C.mulVec c.theta1) heq
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,c.original_probe_one,hpoint,
    Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul] at hprobe
  have hh := congrFun hprobe 1
  have hz : (rankOneJordanUnit (K:=K)).mulVec v 1=0 := by
    simp [rankOneJordanUnit,Matrix.vecMulVec_mulVec,unitVec]
  have hzeroCoord : (unitVec (K:=K) 0) 1=0 := by simp [unitVec]
  rw [Pi.add_apply,Pi.smul_apply,hz,hzeroCoord,smul_zero,zero_add] at hh
  have hm0:∀ i∉G,T.maskLin eta (unitVec 0) i=0:=by
    intro i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hr := c.jordan_special_compat_rowone heta he G hB w c.g hpoint hm0 (hzero w) (unitVec 1)
  simp [unitVec] at hr
  have hrow : (fun q=>(PartialRep T eta G hB (unitVec 1) w).val 1 q)=c.g := by
    funext q
    have hh := congrFun hr q
    simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using hh
  have hone : ((PartialRep T eta G hB (unitVec 1) w).val.mulVec c.theta1) 1=1 := by
    change dotProduct (fun q=>(PartialRep T eta G hB (unitVec 1) w).val 1 q) c.theta1=1
    rw [hrow,c.hg1]
  exact zero_ne_one (hh.trans hone)

#print axioms RegularResponseRows.semi_selected_product_at_least_five
#print axioms RegularResponseRows.jordan_selected_product_at_least_five
end M3Atoms
