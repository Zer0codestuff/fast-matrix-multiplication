import NormalMixedResponse
/-! Complete mixed-compression choice of the additional generic guard
and the matching response coordinates. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem pair_append_of_not_mem (u v z:Fin 3→K)
    (h:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hz:z∉Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K))):
    LinearIndependent K (![u,v,z]:Fin 3→Fin 3→K):=by
  let S:=Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K))
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
  change c 0 • u+c 1 • v+c 2 • z=0 at he
  have hcz:c 2=0:=by
    by_contra hn
    have hmem:c 2 • z∈S:=by
      have hm:c 0 • u+c 1 • v∈S:=S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)) (S.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
      have hneg:c 2 • z= -(c 0 • u+c 1 • v):=eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact he)
      rw [hneg]
      exact S.neg_mem hm
    apply hz
    have hh:=S.smul_mem (c 2)⁻¹ hmem
    rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
  rw [hcz,zero_smul,add_zero] at he
  have hpair:(∑ i:Fin 2,(![c 0,c 1]:Fin 2→K) i • (![u,v]:Fin 2→Fin 3→K) i)=0:=by simpa [Fin.sum_univ_two] using he
  have hh:=Fintype.linearIndependent_iff.mp h _ hpair
  fin_cases j <;> first | exact hh 0 | exact hh 1 | exact hcz

theorem MixedNormalData.generic_guard {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (M:MixedNormalData N):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→
      LinearIndependent K (![(M.B 2).val.mulVec (M.a 0),(M.B 2).val.mulVec (M.a 1),eta]:Fin 3→Fin 3→K):=by
  let f:Fin 2→Fin 3→K:=fun j=>(M.B 2).val.mulVec (M.a j)
  have hf:LinearIndependent K (![f 0,f 1]:Fin 2→Fin 3→K):=by
    convert M.imageLI using 1
    funext j;fin_cases j <;>rfl
  obtain ⟨z,_,hz⟩:=linear_independent_pair_extend3 (f 0) (f 1) hf
  obtain ⟨g,hg,hann⟩:=Submodule.exists_le_ker_of_notMem hz
  obtain ⟨w,hw⟩:=dotLin_surjective g
  have hw0:w≠0:=by
    intro he
    apply hg
    rw [← hw,he]
    simp [dotLin]
  refine ⟨normalLinearPolynomial w,normalLinearPolynomial_nonzero w hw0,?_⟩
  intro eta he
  apply pair_append_of_not_mem _ _ eta hf
  intro hEta
  have hh:=LinearMap.mem_ker.mp (hann hEta)
  rw [← hw] at hh
  change dotProduct w eta=0 at hh
  apply he
  rw [normalLinearPolynomial_eval,hh]

theorem MixedNormalData.eta_not_in_tspan {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (M:MixedNormalData N)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)):
    eta∉Submodule.span K (Set.range M.t):=by
  intro he
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp he
  have hN:Matrix.vecMulVec eta M.r∈N:=by
    rw [← hc,Fin.sum_univ_two,Matrix.add_vecMulVec,Matrix.smul_vecMulVec,Matrix.smul_vecMulVec,← M.B0,← M.B1]
    exact N.add_mem (N.smul_mem _ (M.B 0).property) (N.smul_mem _ (M.B 1).property)
  have hC:Matrix.vecMulVec eta M.r∈normalColumnBank eta:=⟨M.r,rfl⟩
  have hh:Matrix.vecMulVec eta M.r=0:=Submodule.disjoint_def.mp heta _ hN hC
  obtain ⟨i,hi⟩:=exists_nonzero_coord heta0
  obtain ⟨j,hj⟩:=exists_nonzero_coord M.r0
  exact mul_ne_zero hi hj (congrFun (congrFun hh i) j)

set_option backward.isDefEq.respectTransparency false in
theorem MixedNormalData.response_impossible_e7
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (M:MixedNormalData N)
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (he:Module.finrank K (T.physicalE eta)=7)
    (hnz:∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta w i*T.beta B i=0)→B=0)
    (hEtaLI:LinearIndependent K (![(M.B 2).val.mulVec (M.a 0),(M.B 2).val.mulVec (M.a 1),eta]:Fin 3→Fin 3→K)):False:=by
  let t:Fin 3→Fin 3→K:=![M.t 0,M.t 1,eta]
  have hp:(![M.t 0,M.t 1]:Fin 2→Fin 3→K)=M.t:=by funext j;fin_cases j <;>rfl
  have ht:LinearIndependent K t:=by
    apply pair_append_of_not_mem _ _ eta
    · rw [hp];exact M.tLI
    · rw [hp];exact M.eta_not_in_tspan eta heta0 heta
  obtain ⟨b,hb⟩:=dual_three_rows t ht
  let s:Fin 2→Fin 3→K:=![b 0,b 1]
  have hs:LinearIndependent K s:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hh:=congrArg (dotLin (t (Fin.castLE (by decide:2≤3) j))) hc
    simp only [map_sum,map_smul,map_zero,Fin.sum_univ_two] at hh
    change dotProduct (t (Fin.castLE _ j)) (c 0 • b 0+c 1 • b 1)=0 at hh
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul] at hh
    fin_cases j
    · change c 0 • dotProduct (t 0) (b 0)+c 1 • dotProduct (t 0) (b 1)=0 at hh
      simpa [hb] using hh
    · change c 0 • dotProduct (t 1) (b 0)+c 1 • dotProduct (t 1) (b 1)=0 at hh
      simpa [hb] using hh
  have hAnn:∀ j,dotProduct (s j) eta=0:=by
    intro j
    rw [dotProduct_comm]
    fin_cases j
    · exact hb 2 0
    · exact hb 2 1
  have hdot(k j:Fin 2):dotProduct (s k) (M.t j)=if k=j then 1 else 0:=by
    rw [dotProduct_comm]
    fin_cases k <;>fin_cases j <;>first | exact hb 0 0 | exact hb 0 1 | exact hb 1 0 | exact hb 1 1
  let rows:Fin 3→Fin 3→K:=![M.r,Matrix.vecMul (s 0) (M.B 2).val,Matrix.vecMul (s 1) (M.B 2).val]
  have hRow:LinearIndependent K rows:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hzero j
    let q:=c 1 • s 0+c 2 • s 1
    have hq(k:Fin 2):dotProduct q ((M.B 2).val.mulVec (M.a k))=0:=by
      have hh:=congrArg (dotLin (M.a k)) hzero
      simp only [map_sum,map_smul,map_zero,Fin.sum_univ_three] at hh
      change dotProduct (M.a k) (c 0 • M.r+c 1 • Matrix.vecMul (s 0) (M.B 2).val+c 2 • Matrix.vecMul (s 1) (M.B 2).val)=0 at hh
      rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul] at hh
      rw [dotProduct_comm (M.a k) M.r,M.a_ann,smul_zero,zero_add] at hh
      change dotProduct (c 1 • s 0+c 2 • s 1) ((M.B 2).val.mulVec (M.a k))=0
      rw [add_dotProduct,smul_dotProduct,smul_dotProduct,Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,dotProduct_comm _ (M.a k),dotProduct_comm _ (M.a k)]
      exact hh
    have hqe:dotProduct q eta=0:=by rw [show q=c 1 • s 0+c 2 • s 1 from rfl,add_dotProduct,smul_dotProduct,smul_dotProduct,hAnn,hAnn,smul_zero,smul_zero,add_zero]
    have htop:Submodule.span K (Set.range (![(M.B 2).val.mulVec (M.a 0),(M.B 2).val.mulVec (M.a 1),eta]:Fin 3→Fin 3→K))=⊤:=Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hEtaLI,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    have hker:(dotLin q).ker=⊤:=by
      apply top_le_iff.mp
      rw [← htop]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases k
      · exact hq 0
      · exact hq 1
      · exact hqe
    have hq0:q=0:=dotLin_injective (by simpa using LinearMap.ker_eq_top.mp hker)
    have hh:∑ k:Fin 2,(![c 1,c 2]:Fin 2→K) k • s k=0:=by simpa [Fin.sum_univ_two,q] using hq0
    have hc:=Fintype.linearIndependent_iff.mp hs _ hh
    have hc1:c 1=0:=hc 0
    have hc2:c 2=0:=hc 1
    rw [Fin.sum_univ_three] at hzero

    change c 0 • M.r+c 1 • Matrix.vecMul (s 0) (M.B 2).val+c 2 • Matrix.vecMul (s 1) (M.B 2).val=0 at hzero
    simp only [hc1,hc2,zero_smul,add_zero] at hzero
    have hc0:c 0=0:=(smul_eq_zero.mp hzero).resolve_right M.r0
    fin_cases j <;>assumption
  apply normal_matching_chart_impossible h hN hI hi eta heta0 heta s hs hAnn he hnz M.B rows hRow
  · rw [M.B0,Matrix.vecMul_vecMulVec,hdot];simp [rows]
  · rw [M.B1,Matrix.vecMul_vecMulVec,hdot];simp
  · rfl
  · rw [M.B0,Matrix.vecMul_vecMulVec,hdot];simp
  · rw [M.B1,Matrix.vecMul_vecMulVec,hdot];simp [rows]
  · rfl

#print axioms MixedNormalData.generic_guard
#print axioms MixedNormalData.response_impossible_e7
end M3Foundation
