import NormalTripleRowplaneObstruction
import NormalCommonRowChoice
import NormalRankOneSpace
/-! Choose the two dual complement tests from a generic rank-two row,
then one from the other row in the annihilator of eta. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def normalEvalResponseScalarPolynomial (X:Matrix (Fin 3) (Fin 3) K)
    (a s:Fin 3→K) (q:Fin 3):MvPolynomial (Fin 3) K:=
  ∑ k:Fin 3, MvPolynomial.C (X.mulVec a k)*responseRowPolynomial s q k

theorem normalEvalResponseScalarPolynomial_eval (X:Matrix (Fin 3) (Fin 3) K)
    (a s:Fin 3→K) (q:Fin 3) (eta:Fin 3→K):
    MvPolynomial.eval eta (normalEvalResponseScalarPolynomial X a s q)=dotProduct (Matrix.vecMul (responseRow s q eta) X) a:=by
  rw [← Matrix.dotProduct_mulVec]
  simp [normalEvalResponseScalarPolynomial,responseRowPolynomial_eval,dotProduct,mul_comm]

theorem responseRow_specialization (s:Fin 3→K) (hs:s≠0):∃ q:Fin 3,∃ eta:Fin 3→K,responseRow s q eta=s:=by
  obtain ⟨j,hj⟩:=exists_nonzero_coord hs
  obtain ⟨q,hq⟩:=exists_ne j
  let eta:Fin 3→K:=Pi.single q 1-(s q/s j) • Pi.single j 1
  have hq1:eta q=1:=by simp [eta,Pi.single_apply,hq,Ne.symm hq]
  have hdot:dotProduct s eta=0:=by
    rw [show eta=Pi.single q 1-(s q/s j) • Pi.single j 1 from rfl,dotProduct_sub,dotProduct_smul,dotProduct_single,dotProduct_single,mul_one,mul_one,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]
  exact ⟨q,eta,by rw [responseRow,hq1,hdot,one_smul,zero_smul,sub_zero]⟩

set_option backward.isDefEq.respectTransparency false in
theorem normal_rowplane_generic_dual_pair
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2) (hNR:N≤rowOnlyBank (P:=Fin 3) R):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→
      ∃ s a b:Fin 3→K,s≠0∧dotProduct s eta=0∧LinearIndependent K (![normalEvalLin N s a,normalEvalLin N s b]:Fin 2→Module.Dual K N):=by
  classical
  obtain ⟨s,hs⟩:=normal_row_eval_rank_two_exists N hN hrectCol hrectRow
  let A:=normalRowEvaluation N s
  change 2≤Module.finrank K A.range at hs
  have hA:A.range≤R:=by
    rintro _ ⟨X,rfl⟩
    change Matrix.vecMul s X.val∈R
    have he:Matrix.vecMul s X.val=∑ i:Fin 3,s i • (fun j=>X.val i j):=by ext j;simp [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact R.sum_mem (fun i hi=>R.smul_mem _ ((hNR X.property) i))
  have hd:Module.finrank K A.range=2:=by
    have hh:=Submodule.finrank_mono hA
    rw [hR] at hh
    omega
  let C:=Module.finBasisOfFinrankEq K A.range hd
  have hc:LinearIndependent K (fun j:Fin 2=>(C j).val):=C.linearIndependent.map' A.range.subtype (LinearMap.ker_eq_bot.mpr A.range.subtype_injective)
  obtain ⟨X,hX⟩:=(C 0).property
  obtain ⟨Y,hY⟩:=(C 1).property
  have hc':LinearIndependent K (![A X,A Y]:Fin 2→Fin 3→K):=by
    rw [hX,hY]
    convert hc using 1
    funext j;fin_cases j <;>rfl
  obtain ⟨a,b,haX,haY,hbX,hbY⟩:=dual_pair (A X) (A Y) hc'
  have hs0:s≠0:=by
    intro hz
    have hh:=hc'.ne_zero 0
    change A X≠0 at hh
    exact hh (by simp [A,normalRowEvaluation,hz,rowApply])
  obtain ⟨q,eta0,hη0⟩:=responseRow_specialization s hs0
  let pa:=normalEvalResponseScalarPolynomial X.val a s q
  let pb:=normalEvalResponseScalarPolynomial Y.val b s q
  let pc:=normalEvalResponseScalarPolynomial X.val b s q
  let pd:=normalEvalResponseScalarPolynomial Y.val a s q
  let p:=pa*pb-pc*pd
  have hp:p≠0:=by
    intro he
    have hh:=congrArg (MvPolynomial.eval eta0) he
    simp only [p,pa,pb,pc,pd,map_mul,map_sub,map_zero,normalEvalResponseScalarPolynomial_eval,hη0] at hh
    change dotProduct (A X) a*dotProduct (A Y) b-dotProduct (A X) b*dotProduct (A Y) a=0 at hh
    rw [dotProduct_comm (A X) a,dotProduct_comm (A Y) b,dotProduct_comm (A X) b,dotProduct_comm (A Y) a,haX,hbY,hbX,haY,one_mul,zero_mul,sub_zero] at hh
    exact one_ne_zero hh
  refine ⟨p,hp,?_⟩
  intro eta hη
  let t:=responseRow s q eta
  have hdet:dotProduct (Matrix.vecMul t X.val) a*dotProduct (Matrix.vecMul t Y.val) b-
      dotProduct (Matrix.vecMul t X.val) b*dotProduct (Matrix.vecMul t Y.val) a≠0:=by
    simpa [p,pa,pb,pc,pd,normalEvalResponseScalarPolynomial_eval,t] using hη
  have ht:t≠0:=by intro hz;apply hdet;simp [hz]
  refine ⟨t,a,b,ht,responseRow_ann s q eta,?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
  have h0:=LinearMap.congr_fun he X
  have h1:=LinearMap.congr_fun he Y
  change c 0*dotProduct (Matrix.vecMul t X.val) a+c 1*dotProduct (Matrix.vecMul t X.val) b=0 at h0
  change c 0*dotProduct (Matrix.vecMul t Y.val) a+c 1*dotProduct (Matrix.vecMul t Y.val) b=0 at h1
  have h0':c 0*(dotProduct (Matrix.vecMul t X.val) a*dotProduct (Matrix.vecMul t Y.val) b-
      dotProduct (Matrix.vecMul t X.val) b*dotProduct (Matrix.vecMul t Y.val) a)=0:=by
    linear_combination dotProduct (Matrix.vecMul t Y.val) b*h0-dotProduct (Matrix.vecMul t X.val) b*h1
  have h1':c 1*(dotProduct (Matrix.vecMul t X.val) a*dotProduct (Matrix.vecMul t Y.val) b-
      dotProduct (Matrix.vecMul t X.val) b*dotProduct (Matrix.vecMul t Y.val) a)=0:=by
    linear_combination dotProduct (Matrix.vecMul t X.val) a*h1-dotProduct (Matrix.vecMul t Y.val) a*h0
  fin_cases j
  · exact (mul_eq_zero.mp h0').resolve_right hdet
  · exact (mul_eq_zero.mp h1').resolve_right hdet

set_option backward.isDefEq.respectTransparency false in
theorem normal_rowplane_adapted_complement
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2) (hNR:N≤rowOnlyBank (P:=Fin 3) R)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (s a b:Fin 3→K) (hs:s≠0) (hAnn:dotProduct s eta=0)
    (hAB:LinearIndependent K (![normalEvalLin N s a,normalEvalLin N s b]:Fin 2→Module.Dual K N)):
    ∃ D:NormalComplement (J:=Fin 3) N,∃ r theta:Fin 2→Fin 3→K,
      LinearIndependent K r∧(∀ j,dotProduct (r j) eta=0)∧(∀ j,dotProduct (D.s j) eta=0)∧
      (∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)∧
      LinearIndependent K (![Matrix.vecMul (r 0) (D.basis 0).val,Matrix.vecMul (r 0) (D.basis 1).val]:Fin 2→Fin 3→K) := by
  classical
  let H:Submodule K (Fin 3→K):=(dotLin eta).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two eta heta0
  have hsH:s∈H:=LinearMap.mem_ker.mpr ((dotProduct_comm _ _).trans hAnn)
  obtain ⟨t,ht,hLI,hspan⟩:=pair_basis_of_nonzero H hH s hsH hs
  have hLI':LinearIndependent K (![s,t]:Fin 2→Fin 3→K):=normal_pair_swap _ _ hLI
  have htAnn:dotProduct t eta=0:=by have hh:=LinearMap.mem_ker.mp ht;exact (dotProduct_comm _ _).trans hh
  have htop:=normalEval_pair_top_disjoint N eta t s heta0 heta hspan.symm
  let S:=Submodule.span K (Set.range (![normalEvalLin N s a,normalEvalLin N s b]:Fin 2→Module.Dual K N))
  have hS:Module.finrank K S=2:=by rw [finrank_span_eq_card hAB,Fintype.card_fin]
  have hEq:S=(normalEvalLin N s).range:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact ⟨a,rfl⟩
      · exact ⟨b,rfl⟩
    · rw [hS]
      let F: (Fin 3→K)→ₗ[K]Module.Dual K N:=normalEvalLin N s
      have hFker:laneAnnihilator R≤F.ker:=by
        intro v hv
        apply LinearMap.mem_ker.mpr
        apply LinearMap.ext
        intro X
        change dotProduct (Matrix.vecMul s X.val) v=0
        have hh:=rowBank_annihilator_kills R v hv X.val (hNR X.property)
        rw [← Matrix.dotProduct_mulVec,hh,dotProduct_zero]
      have hd:=LinearMap.finrank_range_add_finrank_ker F
      have hdim:=laneAnnihilator_finrank R
      have hK:=Submodule.finrank_mono hFker
      rw [hR,Fintype.card_fin] at hdim
      change Module.finrank K F.range≤2
      simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
      omega
  have htOut:¬(normalEvalLin N t).range≤S:=by
    intro hle
    have hh:(normalEvalLin N t).range⊔(normalEvalLin N s).range≤S:=sup_le hle (by rw [hEq])
    rw [htop] at hh
    have hd:=Submodule.finrank_mono hh
    rw [finrank_top,Subspace.dual_finrank_eq,hN,hS] at hd
    omega
  obtain ⟨f,hf,hfOut⟩:=Set.not_subset.mp htOut
  obtain ⟨c,hc⟩:=hf
  let l:Fin 3→Module.Dual K N:=![normalEvalLin N s a,normalEvalLin N s b,f]
  have hli:LinearIndependent K l:=by
    apply Fintype.linearIndependent_iff.mpr
    intro w he j
    simp only [Fin.sum_univ_three,l,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
    change w 0 • normalEvalLin N s a+w 1 • normalEvalLin N s b+w 2 • f=0 at he
    have h2:w 2=0:=by
      by_contra hn
      have hm:w 0 • normalEvalLin N s a+w 1 • normalEvalLin N s b∈S:=S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)) (S.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
      have hh:w 2 • f∈S:=by
        have hneg:w 2 • f= -(w 0 • normalEvalLin N s a+w 1 • normalEvalLin N s b):=eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact he)
        rw [hneg];exact S.neg_mem hm
      have hh':=S.smul_mem (w 2)⁻¹ hh
      rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh'
      exact hfOut hh'
    rw [h2,zero_smul,add_zero] at he
    have hh:∑ i:Fin 2,(![w 0,w 1]:Fin 2→K) i • (![normalEvalLin N s a,normalEvalLin N s b]:Fin 2→Module.Dual K N) i=0:=by simpa [Fin.sum_univ_two] using he
    have hz:=Fintype.linearIndependent_iff.mp hAB _ hh
    fin_cases j <;>first |exact hz 0|exact hz 1|exact h2
  have htop':Submodule.span K (Set.range l)=⊤:=Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli,Fintype.card_fin,Subspace.dual_finrank_eq,hN])
  let L:=Module.Basis.mk hli (by rw [htop'])
  let B:=L.dualBasis.map (Module.evalEquiv K N).symm
  have hB (j k:Fin 3):l j (B k)=if j=k then 1 else 0 := by
    have hh:L j=l j:=by simp [L]
    rw [← hh]
    change L j ((Module.evalEquiv K N).symm (L.dualBasis k))=_
    rw [Module.apply_evalEquiv_symm_apply,Module.Basis.dualBasis_apply_self]
  let D:NormalComplement (J:=Fin 3) N:=⟨B,![a,b,c],![s,s,t],by
    intro j k
    have hh:=hB j k
    fin_cases j
    · exact (normalEvalLin_trace N s a (B k)).symm.trans hh
    · exact (normalEvalLin_trace N s b (B k)).symm.trans hh
    · change f (B k)=_ at hh
      rw [← hc,normalEvalLin_trace] at hh
      exact hh ⟩
  obtain ⟨x,y,hxs,hxt,hys,hyt⟩:=dual_pair s t hLI'
  refine ⟨D,![s,t],![x,y],hLI',?_,?_,?_,?_⟩
  · intro j;fin_cases j <;>assumption
  · intro j;fin_cases j <;>first |exact hAnn|exact htAnn
  · intro j k;fin_cases j <;>fin_cases k
    · exact (dotProduct_comm s x).trans hxs
    · exact (dotProduct_comm s y).trans hys
    · exact (dotProduct_comm t x).trans hxt
    · exact (dotProduct_comm t y).trans hyt
  · apply Fintype.linearIndependent_iff.mpr
    intro c he j
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
    change c 0 • Matrix.vecMul s (B 0).val+c 1 • Matrix.vecMul s (B 1).val=0 at he
    have hh:=congrArg (dotLin a) he
    have hh':=congrArg (dotLin b) he
    change dotProduct a (c 0 • Matrix.vecMul s (B 0).val+c 1 • Matrix.vecMul s (B 1).val)=dotProduct a 0 at hh
    change dotProduct b (c 0 • Matrix.vecMul s (B 0).val+c 1 • Matrix.vecMul s (B 1).val)=dotProduct b 0 at hh'
    have ha0:dotProduct a (Matrix.vecMul s (B 0).val)=1:=(dotProduct_comm _ _).trans (hB 0 0)
    have ha1:dotProduct a (Matrix.vecMul s (B 1).val)=0:=(dotProduct_comm _ _).trans (hB 0 1)
    have hb0:dotProduct b (Matrix.vecMul s (B 0).val)=0:=(dotProduct_comm _ _).trans (hB 1 0)
    have hb1:dotProduct b (Matrix.vecMul s (B 1).val)=1:=(dotProduct_comm _ _).trans (hB 1 1)
    rw [dotProduct_zero,dotProduct_add,dotProduct_smul,dotProduct_smul,ha0,ha1,smul_zero,smul_eq_mul,mul_one,add_zero] at hh
    rw [dotProduct_zero,dotProduct_add,dotProduct_smul,dotProduct_smul,hb0,hb1,smul_zero,smul_eq_mul,mul_one,zero_add] at hh'

    fin_cases j <;>assumption

#print axioms normal_rowplane_generic_dual_pair
#print axioms normal_rowplane_adapted_complement
end M3Foundation
