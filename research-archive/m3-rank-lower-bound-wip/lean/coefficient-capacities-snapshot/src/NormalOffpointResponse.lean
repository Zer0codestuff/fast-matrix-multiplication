import NormalCommonRowChoice
import NormalTripleGeneric
import NormalFixedClasses
import NativeFiveStrict
/-! Full-rank inactive U factors are forced into the offpoint V-at-y
line by rerunning the exact stationary response at a new generic eta.
The physical stationary space is held fixed across the rescaling. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_full_U_offpoint_eval
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hI:Fintype.card I≤15) (hU:∀ i,T.U i≠0)
    (s:Fin 3→K) (hs:Function.Injective (normalRowEvaluation N s))
    (eta0 u₀:Fin 3→K) (c0:I→K) (hc0:∀ i,c0 i≠0)
    (h10:∀ i,(T.rescaleU c0).maskLin eta0 u₀ i=1)
    (hgen0:MMRank.MatrixDirectionGeneric T.U eta0)
    (hi0:Function.Injective (T.rescaleU c0).gammaLin)
    (hEq0:(T.rescaleU c0).conductorD eta0=(T.rescaleU c0).conductorE eta0)
    (y u:Fin 3→K) (hy:y≠0) (hu:u≠0)
    (hNy:∀ C∈N,C.mulVec y∈K∙u)
    (hEy:Module.finrank K (((T.rescaleU c0).physicalE eta0).map (rightApply (S:=Fin 3) y))≤2) :
    ∀ i,(T.U i).rank=3→(T.V i).mulVec y∈K∙u := by
  classical
  let E0:=(T.rescaleU c0).physicalE eta0
  let S:=E0.map (rightApply (S:=Fin 3) y)
  change Module.finrank K S≤2 at hEy
  have hS:S≠⊤:=by
    intro he;rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hEy;omega
  let Full:={i:I // (T.U i).rank=3}
  let H1:Full→Submodule K (Fin 3→K):=fun i=>S.comap (T.U i.val).mulVecLin
  let H2:Full→Submodule K (Fin 3→K):=fun i=>(K∙u)⊔(K∙((T.V i.val).mulVec y))
  have hH1(i:Full):H1 i≠⊤:=by
    intro he
    apply hS
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hi:=square_rank_three_det_ne_zero (T.U i.val) i.property
    have hsurj:Function.Surjective (T.U i.val).mulVec:=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))
    obtain ⟨z,hz⟩:=hsurj x
    have hmem:z∈H1 i:=by rw [he];exact Submodule.mem_top
    rw [← hz]
    exact hmem
  have hH2(i:Full):H2 i≠⊤:=by
    have h1:Module.finrank K (K∙u)=1:=finrank_span_singleton hu
    have h2:Module.finrank K (K∙((T.V i.val).mulVec y))≤1:=by
      by_cases hz:(T.V i.val).mulVec y=0
      · rw [hz,Submodule.span_zero_singleton,finrank_bot];try decide
      · rw [finrank_span_singleton hz]
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq (K∙u) (K∙((T.V i.val).mulVec y))
    intro he
    change Module.finrank K (H2 i)+_=_ at hh
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  let H:Sum Full Full→Submodule K (Fin 3→K):=Sum.elim H1 H2
  have hH(j:Sum Full Full):H j≠⊤:=by cases j with | inl i=>exact hH1 i | inr i=>exact hH2 i
  obtain ⟨p,hp,hrow⟩:=commonrow_response_generic_open N hN s hs
  obtain ⟨g,hg,hgood⟩:=MMRank.polynomial_open_matrixSubspaceGeneric (fun _:Unit=>(1:Matrix (Fin 3) (Fin 3) K)) H
  obtain ⟨eta,v₀,c,hpg,heta0,heta,hgen,hc,h1,hR,hnz,hi,_,_,hd,hde,he⟩:=
    normal_triple_generic_normalized h hN hrectCol hrectRow hI hU (p*g) (mul_ne_zero hp hg)
  have heval:MvPolynomial.eval eta p*MvPolynomial.eval eta g≠0:=by simpa using hpg
  have hpη:MvPolynomial.eval eta p≠0:=fun hz=>heval (by rw [hz,zero_mul])
  have hgη:MvPolynomial.eval eta g≠0:=fun hz=>heval (by rw [hz,mul_zero])
  have hAvoid:∀ j,eta∉H j:=by
    intro j hj
    apply hH j
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hh:=hgood eta hgη j () (by simpa using hj) x
    simpa using hh
  obtain ⟨s',hsη,hs'⟩:=hrow eta hpη
  let R:=T.rescaleU c
  change 6≤Module.finrank K (R.conductorD eta) at hd
  change Module.finrank K (R.conductorD eta)≤Module.finrank K (R.conductorE eta) at hde
  change Module.finrank K (R.conductorE eta)≤7 at he
  have hE6le:6≤Module.finrank K (R.physicalE eta):=by
    rw [R.normal_finrank_physicalE_of_injective hi eta]
    omega
  obtain ⟨D,hD,hE6,hResponse⟩:=normal_commonrow_response_from_row_eval hR hN hI hi eta s' heta0 heta hs' hsη hE6le
  have he6:Module.finrank K (R.conductorE eta)=6:=by
    rw [← R.normal_finrank_physicalE_of_injective hi eta]
    exact hE6
  have hOne:1∈R.maskSpace eta:=⟨v₀,funext h1⟩
  have hEq:R.conductorD eta=R.conductorE eta:=
    Submodule.eq_of_le_of_finrank_le (R.conductorD_le_E_of_one eta hOne) (by omega)
  have hFixed:R.physicalE eta=E0:=
    (physical_stationary_fixed_under_rescale T eta0 eta u₀ v₀ c0 c hc0 hc h10 h1 hgen0 hgen hi0 hi hEq0 hEq).symm
  intro i hiU
  let f:Full:=⟨i,hiU⟩
  have hAvoid1:(T.U i).mulVec eta∉S:=hAvoid (Sum.inl f)
  have hAvoid2:eta∉(K∙u)⊔(K∙((T.V i).mulVec y)):=hAvoid (Sum.inr f)
  let W:=(R.liftNormal D).V i
  have hWy:W.mulVec y∈K∙eta:=by
    by_contra hn
    obtain ⟨f',hf,hann⟩:=Submodule.exists_le_ker_of_notMem hn
    obtain ⟨v,hv⟩:=dotLin_surjective f'
    have hvη:dotProduct v eta=0:=by
      change dotLin v eta=0
      rw [hv]
      exact LinearMap.mem_ker.mp (hann (Submodule.mem_span_singleton_self _))
    have hV0:dotProduct v (W.mulVec y)≠0:=by
      change dotLin v (W.mulVec y)≠0
      rw [hv]
      exact hf
    have hh:=hResponse i v hvη
    rw [hFixed] at hh
    have hS':(Matrix.vecMulVec ((R.U i).mulVec eta) (Matrix.vecMul v W)).mulVec y∈S:=⟨_,hh,rfl⟩
    rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul,← Matrix.dotProduct_mulVec] at hS'
    have hm:=S.smul_mem (dotProduct v (W.mulVec y))⁻¹ hS'
    rw [smul_smul,inv_mul_cancel₀ hV0,one_smul] at hm
    change ((c i)⁻¹ • T.U i).mulVec eta∈S at hm
    rw [Matrix.smul_mulVec] at hm
    have hm':c i • ((c i)⁻¹ • (T.U i).mulVec eta)∈S:=S.smul_mem _ hm
    rw [smul_smul,mul_inv_cancel₀ (hc i),one_smul] at hm'
    exact hAvoid1 hm'
  have hDiff:T.V i-W∈N:=by
    change T.V i-(T.V i-∑ j,tracePairLin (D.test j) (T.V i) • (D.basis j).val)∈N
    rw [sub_sub_cancel]
    exact N.sum_mem (fun j hj=>N.smul_mem _ (D.basis j).property)
  have hDline:(T.V i-W).mulVec y∈K∙u:=hNy _ hDiff
  rw [Matrix.sub_mulVec] at hDline
  by_contra hn
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hWy
  have ha0:a≠0:=by
    intro hz
    rw [hz,zero_smul] at ha
    rw [← ha,sub_zero] at hDline
    exact hn hDline
  have hsum: a • eta∈(K∙u)⊔(K∙((T.V i).mulVec y)):=by
    rw [ha]
    have hX:(T.V i).mulVec y∈(K∙u)⊔(K∙((T.V i).mulVec y)):=(le_sup_right : (K∙((T.V i).mulVec y))≤(K∙u)⊔(K∙((T.V i).mulVec y))) (Submodule.mem_span_singleton_self _)
    have hY:(T.V i).mulVec y-W.mulVec y∈(K∙u)⊔(K∙((T.V i).mulVec y)):=(le_sup_left : (K∙u)≤(K∙u)⊔(K∙((T.V i).mulVec y))) hDline
    have hh:=Submodule.sub_mem _ hX hY
    rwa [sub_sub_cancel] at hh
  have hh:=Submodule.smul_mem ((K∙u)⊔(K∙((T.V i).mulVec y))) a⁻¹ hsum
  rw [smul_smul,inv_mul_cancel₀ ha0,one_smul] at hh
  exact hAvoid2 hh

#print axioms normal_full_U_offpoint_eval
end M3Foundation
