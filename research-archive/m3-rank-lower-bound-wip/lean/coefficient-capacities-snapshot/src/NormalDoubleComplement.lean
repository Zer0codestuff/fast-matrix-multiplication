import NativeHyperplaneNineteen
/-! Dual normal basis chosen after the response rows, so no
classification of pairs of locally linearly dependent maps is needed. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

def normalEvalLin (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s:Fin 3→K) :
    (Fin 3→K)→ₗ[K]Module.Dual K N where
  toFun a := {
    toFun C:=dotProduct (Matrix.vecMul s C.val) a
    map_add' C E:=by simp [Matrix.vecMul_add,add_dotProduct]
    map_smul' c C:=by simp [Matrix.vecMul_smul,smul_dotProduct] }
  map_add' a b:=by
    apply LinearMap.ext
    intro C
    change dotProduct (Matrix.vecMul s C.val) (a+b)=dotProduct (Matrix.vecMul s C.val) a+dotProduct (Matrix.vecMul s C.val) b
    exact dotProduct_add _ _ _
  map_smul' c a:=by
    apply LinearMap.ext
    intro C
    change dotProduct (Matrix.vecMul s C.val) (c • a)=c • dotProduct (Matrix.vecMul s C.val) a
    exact dotProduct_smul _ _ _

theorem normalEvalLin_add (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s t:Fin 3→K) :
    normalEvalLin N (s+t)=normalEvalLin N s+normalEvalLin N t := by
  ext a C
  simp [normalEvalLin,Matrix.add_vecMul,add_dotProduct]

theorem normalEvalLin_trace (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s a:Fin 3→K) (C:N) :
    normalEvalLin N s a C=tracePairLin (Matrix.vecMulVec a s) C.val := by
  change dotProduct (Matrix.vecMul s C.val) a=traceLinearMap (Matrix.vecMulVec a s) C.val
  rw [traceNormal_outer_eval,Matrix.dotProduct_mulVec]

theorem matrix_mem_normalColumnBank_of_columns (eta:Fin 3→K) (heta:eta≠0)
    (C:Matrix (Fin 3) (Fin 3) K) (h:∀ j,(fun i=>C i j)∈K∙eta) :
    C∈normalColumnBank eta := by
  obtain ⟨i,hi⟩:=exists_nonzero_coord heta
  refine ⟨fun j=>C i j/eta i,?_⟩
  ext k j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (h j)
  have he:=congrFun hc i
  have hk:=congrFun hc k
  change c*eta i=C i j at he
  change c*eta k=C k j at hk
  change eta k*(C i j/eta i)=C k j
  rw [← he,mul_div_cancel_right₀ _ hi,← hk,mul_comm]

theorem normalEval_pair_top_disjoint
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (eta s t:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (hspan:Submodule.span K ({s,t}:Set (Fin 3→K))=(dotLin eta).ker) :
    (normalEvalLin N s).range⊔(normalEvalLin N t).range=⊤ := by
  classical
  by_contra hn
  obtain ⟨x,_,hx⟩:=exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨f,hfx,hf⟩:=Submodule.exists_le_ker_of_notMem hx
  have hf0:f≠0:=by intro he; exact hfx (by rw [he]; rfl)
  let C: N := (Module.evalEquiv K N).symm f
  have hC0:C≠0:=by
    intro he
    apply hf0
    calc
      f=Module.evalEquiv K N C:=(Module.evalEquiv K N).apply_symm_apply f |>.symm
      _=0:=by rw [he,map_zero]
  have hs : Matrix.vecMul s C.val=0 := by
    funext j
    have hh:=LinearMap.mem_ker.mp (hf (show normalEvalLin N s (Pi.single j 1)∈_ from (le_sup_left : (normalEvalLin N s).range≤(normalEvalLin N s).range⊔(normalEvalLin N t).range) ⟨_,rfl⟩))
    rw [← Module.apply_evalEquiv_symm_apply K N] at hh
    change dotProduct (Matrix.vecMul s C.val) (Pi.single j 1)=0 at hh
    rwa [dotProduct_single,mul_one] at hh
  have ht : Matrix.vecMul t C.val=0 := by
    funext j
    have hh:=LinearMap.mem_ker.mp (hf (show normalEvalLin N t (Pi.single j 1)∈_ from (le_sup_right : (normalEvalLin N t).range≤(normalEvalLin N s).range⊔(normalEvalLin N t).range) ⟨_,rfl⟩))
    rw [← Module.apply_evalEquiv_symm_apply K N] at hh
    change dotProduct (Matrix.vecMul t C.val) (Pi.single j 1)=0 at hh
    rwa [dotProduct_single,mul_one] at hh
  have hcol : ∀ j:Fin 3,(fun i=>C.val i j)∈K∙eta := by
    intro j
    by_contra hnot
    obtain ⟨g,hg,hgη⟩:=Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨r,hr⟩:=dotLin_surjective g
    have hrη : r∈(dotLin eta).ker := by
      apply LinearMap.mem_ker.mpr
      have hh:=LinearMap.mem_ker.mp (hgη (Submodule.subset_span (Set.mem_singleton_self eta)))
      rw [← hr] at hh
      change dotProduct r eta=0 at hh
      change dotProduct eta r=0
      simpa only [dotProduct_comm] using hh
    have hann:(dotLin eta).ker≤(dotLin (fun i=>C.val i j)).ker := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      intro v hv
      rcases Set.mem_insert_iff.mp hv with he|hv
      · subst v
        exact LinearMap.mem_ker.mpr (by change dotProduct (fun i=>C.val i j) s=0; rw [dotProduct_comm]; exact congrFun hs j)
      · have he:v=t:=Set.mem_singleton_iff.mp hv
        subst v
        exact LinearMap.mem_ker.mpr (by change dotProduct (fun i=>C.val i j) t=0; rw [dotProduct_comm]; exact congrFun ht j)
    have hz:=LinearMap.mem_ker.mp (hann hrη)
    apply hg
    rw [← hr]
    change dotProduct r (fun i=>C.val i j)=0
    change dotProduct (fun i=>C.val i j) r=0 at hz
    rwa [dotProduct_comm] at hz
  have hmem:C.val∈N⊓normalColumnBank eta:=⟨C.property,matrix_mem_normalColumnBank_of_columns eta heta0 _ hcol⟩
  rw [heta.eq_bot,Submodule.mem_bot] at hmem
  exact hC0 (Subtype.ext hmem)

theorem normalEval_pair_top
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (eta s t:Fin 3→K) (heta:eta∉normalRankOneColumns N)
    (hspan:Submodule.span K ({s,t}:Set (Fin 3→K))=(dotLin eta).ker) :
    (normalEvalLin N s).range⊔(normalEvalLin N t).range=⊤ :=
  normalEval_pair_top_disjoint N eta s t
    (fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)) (normalColumnBank_disjoint N eta heta) hspan

theorem choose_independent_from_two_nonzero_banks {X:Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (hX:Module.finrank K X=2)
    (A B:Submodule K X) (hA:A≠⊥) (hB:B≠⊥) (hAB:A⊔B=⊤) :
    ∃ a∈A,∃ b∈B,LinearIndependent K (![a,b]:Fin 2→X) := by
  classical
  obtain ⟨a,ha,ha0⟩:=A.ne_bot_iff.mp hA
  by_cases hb:B≤K∙a
  · have hA':¬A≤K∙a:=by
      intro he
      have hh:A⊔B≤K∙a:=sup_le he hb
      rw [hAB] at hh
      have hd:=Submodule.finrank_mono hh
      rw [finrank_top,hX,finrank_span_singleton ha0] at hd
      omega
    obtain ⟨b,hbB,hb0⟩:=B.ne_bot_iff.mp hB
    have hline:B=K∙a:=by
      apply Submodule.eq_of_le_of_finrank_le hb
      rw [finrank_span_singleton ha0]
      exact Nat.one_le_iff_ne_zero.mpr (fun he=>hB (Submodule.finrank_eq_zero.mp he))
    have hbline:K∙b=K∙a:=by
      apply Submodule.eq_of_le_of_finrank_le
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        rwa [← hline]
      · rw [finrank_span_singleton ha0,finrank_span_singleton hb0]
    obtain ⟨a',ha'A,ha'⟩:=Set.not_subset.mp hA'
    have hli : LinearIndependent K (![b,a']:Fin 2→X):=(LinearIndependent.pair_iff' hb0).mpr
      (fun c he=>ha' (by rw [← hbline,← he]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have he:=hli.comp (Equiv.swap (0:Fin 2) 1) (Equiv.swap (0:Fin 2) 1).injective
    refine ⟨a',ha'A,b,hbB,?_⟩
    convert he using 1
    funext i; fin_cases i <;> rfl
  · obtain ⟨b,hbB,hb'⟩:=Set.not_subset.mp hb
    exact ⟨a,ha,b,hbB,(LinearIndependent.pair_iff' ha0).mpr
      (fun c he=>hb' (by rw [← he]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))⟩

theorem normal_pair_add_left {X:Type*} [AddCommGroup X] [Module K X]
    (s t:X) (hli:LinearIndependent K (![s,t]:Fin 2→X)) :
    LinearIndependent K (![s+t,t]:Fin 2→X) := by
  obtain ⟨ht,hst⟩:=linearIndependent_fin2.mp hli
  apply linearIndependent_fin2.mpr
  refine ⟨ht,fun c hc=>hst (c-1) ?_⟩
  change c • t=s+t at hc
  change (c-1) • t=s
  rw [sub_smul,one_smul,hc,add_sub_cancel_right]

theorem normal_pair_swap {X:Type*} [AddCommGroup X] [Module K X]
    (s t:X) (hli:LinearIndependent K (![s,t]:Fin 2→X)) :
    LinearIndependent K (![t,s]:Fin 2→X) := by
  have he:=hli.comp (Equiv.swap (0:Fin 2) 1) (Equiv.swap (0:Fin 2) 1).injective
  convert he using 1
  funext i; fin_cases i <;> rfl

theorem normal_double_rows
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=2) (eta:Fin 3→K) (heta:eta∉normalRankOneColumns N) :
    ∃ s t:Fin 3→K, LinearIndependent K (![s,t]:Fin 2→Fin 3→K)∧
      dotProduct s eta=0∧dotProduct t eta=0∧
      (normalEvalLin N s).range≠⊥∧(normalEvalLin N t).range≠⊥∧
      (normalEvalLin N s).range⊔(normalEvalLin N t).range=⊤ := by
  classical
  have heta0:eta≠0:=fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)
  let H:Submodule K (Fin 3→K):=(dotLin eta).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two eta heta0
  have hH0:H≠⊥:=by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨t,ht,ht0⟩:=H.ne_bot_iff.mp hH0
  obtain ⟨s,hs,hli,hspan⟩:=pair_basis_of_nonzero H hH t ht ht0
  have hs0:dotProduct s eta=0:=by
    have hh:dotProduct eta s=0:=LinearMap.mem_ker.mp hs
    rwa [dotProduct_comm] at hh
  have ht0':dotProduct t eta=0:=by
    have hh:dotProduct eta t=0:=LinearMap.mem_ker.mp ht
    rwa [dotProduct_comm] at hh
  have htop:=normalEval_pair_top N eta s t heta hspan.symm
  by_cases hS:(normalEvalLin N s).range=⊥
  · have hT:(normalEvalLin N t).range=⊤:=by simpa [hS] using htop
    have hT0:(normalEvalLin N t).range≠⊥:=by
      intro he
      rw [he] at hT
      have hd:=congrArg (fun E:Submodule K (Module.Dual K N)=>Module.finrank K E) hT
      rw [finrank_bot,finrank_top,Subspace.dual_finrank_eq,hN] at hd
      omega
    have hsum:normalEvalLin N (s+t)=normalEvalLin N t:=by
      rw [normalEvalLin_add,LinearMap.range_eq_bot.mp hS,zero_add]
    refine ⟨s+t,t,normal_pair_add_left s t hli,?_,ht0',?_,hT0,?_⟩
    · rw [add_dotProduct,hs0,ht0',add_zero]
    · rw [hsum]; exact hT0
    · rw [hsum,sup_idem,hT]
  · by_cases hT:(normalEvalLin N t).range=⊥
    · have hS':(normalEvalLin N s).range=⊤:=by simpa [hT] using htop
      have hsum:normalEvalLin N (s+t)=normalEvalLin N s:=by
        rw [normalEvalLin_add,LinearMap.range_eq_bot.mp hT,add_zero]
      refine ⟨s,s+t,?_,hs0,?_,hS,?_,?_⟩
      · exact normal_pair_swap _ _ (by rw [add_comm]; exact normal_pair_add_left t s (normal_pair_swap s t hli))
      · rw [add_dotProduct,hs0,ht0',add_zero]
      · rw [hsum]; exact hS
      · rw [hsum,sup_idem,hS']
    · exact ⟨s,t,hli,hs0,ht0',hS,hT,htop⟩

theorem normal_double_choose_complement
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=2)
    (eta:Fin 3→K) (heta:eta∉normalRankOneColumns N) :
    ∃ D:NormalComplement (J:=Fin 2) N,∃ theta:Fin 2→Fin 3→K,
      LinearIndependent K D.s∧(∀ j,dotProduct (D.s j) eta=0)∧
      (∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0) := by
  classical
  obtain ⟨s,t,hli,hs,ht,hS,hT,htop⟩:=normal_double_rows N hN eta heta
  have hd:Module.finrank K (Module.Dual K N)=2:=by rw [Subspace.dual_finrank_eq,hN]
  obtain ⟨f,hf,g,hg,hfg⟩:=choose_independent_from_two_nonzero_banks hd _ _ hS hT htop
  obtain ⟨a,ha⟩:=hf
  obtain ⟨b,hb⟩:=hg
  let F:Fin 2→Module.Dual K N:=![f,g]
  have hspan:Submodule.span K (Set.range F)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hfg,Fintype.card_fin,hd]
  let B0:=Module.Basis.mk hfg (by change ⊤≤Submodule.span K (Set.range F); rw [hspan])
  let B:=B0.dualBasis.map (Module.evalEquiv K N).symm
  have hB (j k:Fin 2):F j (B k)=if j=k then 1 else 0 := by
    have hh:B0 j=F j:=by simp [B0,F]
    rw [← hh]
    change B0 j ((Module.evalEquiv K N).symm (B0.dualBasis k))=_
    rw [Module.apply_evalEquiv_symm_apply,Module.Basis.dualBasis_apply_self]
  let D:NormalComplement (J:=Fin 2) N:={
    basis:=B
    a:=![a,b]
    s:=![s,t]
    dual:=by
      intro j k
      have hh:=hB j k
      fin_cases j
      · change f (B k)=_ at hh
        rw [← ha,normalEvalLin_trace] at hh
        exact hh
      · change g (B k)=_ at hh
        rw [← hb,normalEvalLin_trace] at hh
        exact hh }
  obtain ⟨x,y,hxs,hxt,hys,hyt⟩:=dual_pair s t hli
  refine ⟨D,![x,y],hli,?_,?_⟩
  · intro j; fin_cases j <;> first | exact hs | exact ht
  · intro j k
    fin_cases j <;> fin_cases k
    · exact (dotProduct_comm s x).trans hxs
    · exact (dotProduct_comm s y).trans hys
    · exact (dotProduct_comm t x).trans hxt
    · exact (dotProduct_comm t y).trans hyt


#print axioms normalEval_pair_top
#print axioms choose_independent_from_two_nonzero_banks
#print axioms normal_double_choose_complement
end M3Foundation
