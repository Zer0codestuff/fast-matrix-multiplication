import AlternatingPairMatching
import NormalMatchingChart
/-! Alternating evaluation normals are rank-one free and always admit the
matching response chart, without a change of physical tape coordinates. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def normalAltMatrix {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (s:Fin 3→K):Matrix (Fin 3) (Fin 3) K:=fun i j=>C (Matrix.vecMul s (B j).val) i

noncomputable def normalAltKernel {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K)):
    (Fin 3→K)→ₗ[K](Fin 3→K) where
  toFun s:=alternatingKernelVector (normalAltMatrix B C s)
  map_add' s t:=by
    funext j;fin_cases j <;>simp [normalAltMatrix,alternatingKernelVector,Matrix.add_vecMul,map_add,Pi.add_apply,neg_add,add_comm]
  map_smul' c s:=by
    funext j;fin_cases j <;>simp [normalAltMatrix,alternatingKernelVector,Matrix.smul_vecMul,map_smul,Pi.smul_apply,smul_eq_mul] <;>ring

theorem normalAltKernel_injective {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hAlt:∀ s:Fin 3→K,∃ a x y:K,normalAltMatrix B C s= !![0,a,y;-a,0,-x;-y,x,0])
    (hSep:∀ s t:Fin 3→K,(∀ j,C (Matrix.vecMul s (B j).val)=C (Matrix.vecMul t (B j).val))→ s=t):
    Function.Injective (normalAltKernel B C):=by
  intro s t he
  apply hSep s t
  have hh:normalAltMatrix B C s=normalAltMatrix B C t:=by
    rw [alternating_from_kernel _ (hAlt s),alternating_from_kernel _ (hAlt t)]
    exact congrArg alternatingFromKernel he
  intro j
  funext i
  exact congrFun (congrFun hh i) j

theorem normalAltMatrix_mulVec {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (s:Fin 3→K) (x:N):
    (normalAltMatrix B C s).mulVec (B.equivFun x)=C (Matrix.vecMul s x.val):=by
  have hh:=congrArg (C.toLinearMap.comp (normalRowEvaluation N s)) (B.sum_repr x)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  funext i
  have hi:=congrFun hh i
  change (∑ j:Fin 3,B.repr x j*C (Matrix.vecMul s (B j).val) i)=_ at hi
  change (∑ j:Fin 3,C (Matrix.vecMul s (B j).val) i*B.repr x j)=_
  change (∑ j:Fin 3,B.repr x j*C (Matrix.vecMul s (B j).val) i)=C (Matrix.vecMul s x.val) i at hi
  simpa only [mul_comm] using hi

theorem normal_alt_has_no_rankone
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hAlt:∀ s:Fin 3→K,∃ a x y:K,normalAltMatrix B C s= !![0,a,y;-a,0,-x;-y,x,0])
    (hSep:Function.Injective (normalAltKernel B C))
    (t r:Fin 3→K) (ht:t≠0) (hr:r≠0):Matrix.vecMulVec t r∉N:=by
  intro hN
  let X:N:=⟨Matrix.vecMulVec t r,hN⟩
  have hX0:X≠0:=by
    intro he
    obtain ⟨i,hi⟩:=exists_nonzero_coord ht
    obtain ⟨j,hj⟩:=exists_nonzero_coord hr
    have hh:=congrFun (congrFun (congrArg Subtype.val he) i) j
    exact mul_ne_zero hi hj hh
  let x:=B.equivFun X
  have hx:x≠0:=fun he=>hX0 (B.equivFun.injective (he.trans (map_zero B.equivFun).symm))
  let H:Submodule K (Fin 3→K):=(dotLin t).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two t ht
  let D:=Module.finBasisOfFinrankEq K H hH
  let s:Fin 2→Fin 3→K:=fun j=>(D j).val
  have hs:LinearIndependent K s:=D.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  have hk:LinearIndependent K (normalAltKernel B C ∘ s):=hs.map' _ (LinearMap.ker_eq_bot.mpr hSep)
  have hm(j:Fin 2):x∈K∙(normalAltKernel B C (s j)):=by
    have hsj:dotProduct (s j) t=0:=by
      have hh:=LinearMap.mem_ker.mp (D j).property
      change dotProduct t (s j)=0 at hh
      simpa only [dotProduct_comm] using hh
    have he:Matrix.vecMul (s j) X.val=0:=by
      change Matrix.vecMul (s j) (Matrix.vecMulVec t r)=0
      rw [Matrix.vecMul_vecMulVec,hsj,zero_smul]
    have hz:(normalAltMatrix B C (s j)).mulVec x=0:=by rw [normalAltMatrix_mulVec,he,map_zero]
    rw [alternating_from_kernel _ (hAlt (s j))] at hz
    exact alternating_kernel_zero_line _ _ (hk.ne_zero j) hz
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm 0)
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hm 1)
  have hc0:c≠0:=by intro he;rw [he,zero_smul] at hc;exact hx hc.symm
  have he:∑ j:Fin 2,(![c,-d]:Fin 2→K) j • (normalAltKernel B C ∘ s) j=0:=by
    simp [Fin.sum_univ_two,hc,hd]
  exact hc0 (Fintype.linearIndependent_iff.mp hk _ he 0)

set_option backward.isDefEq.respectTransparency false in
theorem normal_alt_response_impossible_e7
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (he:Module.finrank K (T.physicalE eta)=7)
    (hnz:∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta w i*T.beta B i=0)→B=0)
    (B:Module.Basis (Fin 3) K N) (C:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hAlt:∀ s:Fin 3→K,∃ a x y:K,normalAltMatrix B C s= !![0,a,y;-a,0,-x;-y,x,0])
    (hSep:Function.Injective (normalAltKernel B C)):False:=by
  let H:Submodule K (Fin 3→K):=(dotLin eta).ker
  let S:=Module.finBasisOfFinrankEq K H (normal_perp_dim_two eta heta0)
  let r:Fin 2→Fin 3→K:=fun j=>(S j).val
  have hr:LinearIndependent K r:=S.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  have hη:∀ j,dotProduct (r j) eta=0:=by
    intro j
    have hh:=LinearMap.mem_ker.mp (S j).property
    change dotProduct eta (r j)=0 at hh
    simpa only [dotProduct_comm] using hh
  have hk:LinearIndependent K (normalAltKernel B C ∘ r):=hr.map' _ (LinearMap.ker_eq_bot.mpr hSep)
  have hk':LinearIndependent K (![normalAltKernel B C (r 0),normalAltKernel B C (r 1)]:Fin 2→Fin 3→K):=by
    convert hk using 1
    funext j;fin_cases j <;>rfl
  obtain ⟨x,v,hx,hv,h00,h01,h02,h10,h11,h12⟩:=alternating_pair_matching _ _ hk'
  let z:Fin 3→N:=B.equivFun.symm ∘ x
  have hz:LinearIndependent K z:=hx.map' B.equivFun.symm.toLinearMap (LinearMap.ker_eq_bot.mpr B.equivFun.symm.injective)
  have htop:Submodule.span K (Set.range z)=⊤:=Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hz,Fintype.card_fin,hN])
  let B':=Module.Basis.mk hz (by rw [htop])
  have hB'(j:Fin 3):B' j=z j:=by simp [B']
  let rows:Fin 3→Fin 3→K:=C.symm ∘ v
  have hRows:LinearIndependent K rows:=hv.map' C.symm.toLinearMap (LinearMap.ker_eq_bot.mpr C.symm.injective)
  have hEq(k:Fin 2)(j:Fin 3):C (Matrix.vecMul (r k) (B' j).val)=(alternatingFromKernel (normalAltKernel B C (r k))).mulVec (x j):=by
    change C (Matrix.vecMul (r k) (B' j).val)=(alternatingFromKernel (alternatingKernelVector (normalAltMatrix B C (r k)))).mulVec (x j)
    rw [← alternating_from_kernel _ (hAlt (r k)),hB']
    have he:B.equivFun (z j)=x j:=B.equivFun.apply_symm_apply _
    rw [← he]
    exact (normalAltMatrix_mulVec B C (r k) (z j)).symm
  apply normal_matching_chart_impossible h hN hI hi eta heta0 heta r hr hη he hnz B' rows hRows
  · apply C.injective;rw [hEq 0 0,h00];simp [rows]
  · apply C.injective;rw [hEq 0 1,h01,map_zero]
  · apply C.injective;rw [hEq 0 2,h02];simp [rows]
  · apply C.injective;rw [hEq 1 0,h10,map_zero]
  · apply C.injective;rw [hEq 1 1,h11];simp [rows]
  · apply C.injective;rw [hEq 1 2,h12];simp [rows]

#print axioms normal_alt_has_no_rankone
#print axioms normal_alt_response_impossible_e7
end M3Foundation
