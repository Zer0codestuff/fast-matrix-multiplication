import H4ShortScalarExtension

/-! Obtain the matched chain gauge over the original scalar field;
only the purity test and distinct-range proof use an algebraically
closed extension. -/
noncomputable section
namespace M3Integration
open Classical Module M3Atoms
open scoped Matrix BigOperators
variable {F L:Type*} [Field F] [Field L] [IsAlgClosed L]

theorem chainRightGauge_det_nonzero_generic {V:Type*} [AddCommGroup V] [Module F V]
    (A B:V→ₗ[F](Fin 3→F)) (hA:Function.Injective A)
    (v w:V) (hv:v≠0) (hw:w∉F∙v) (hBw:B w∉A.range):
    (chainRightGauge (A v) (A w) (B w)).det≠0 := by
  let G:=chainRightGauge (A v) (A w) (B w)
  intro hz
  obtain ⟨x,hx,hx0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he:x 0 • B w + -(x 1) • A w+x 2 • A v=0:=by
    funext p
    have hh:=congrFun hx0 p
    simp [G,chainRightGauge,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
    linear_combination hh
  have h0:x 0=0:=by
    by_contra hn
    apply hBw
    have hmem:x 0 • B w∈A.range:=by
      have he':x 0 • B w= -(-(x 1) • A w+x 2 • A v):=by
        have hh:x 0 • B w+(-(x 1) • A w+x 2 • A v)=0:=by rw [←add_assoc];exact he
        exact eq_neg_of_add_eq_zero_left hh
      rw [he']
      exact A.range.neg_mem (A.range.add_mem (A.range.smul_mem _ ⟨w,rfl⟩) (A.range.smul_mem _ ⟨v,rfl⟩))
    exact (A.range.smul_mem_iff hn).mp hmem
  have hA0:A (-(x 1) • w+x 2 • v)=0:=by
    rw [map_add,map_smul,map_smul]
    simpa [h0] using he
  have hvw:-(x 1) • w+x 2 • v=0:=hA (hA0.trans (map_zero A).symm)
  have h1:x 1=0:=by
    by_contra hn
    apply hw
    have he:-(x 1) • w= -(x 2 • v):=eq_neg_of_add_eq_zero_left hvw
    refine (F∙v).smul_mem_iff (neg_ne_zero.mpr hn) |>.mp ?_
    rw [he]
    exact (F∙v).neg_mem ((F∙v).smul_mem _ (Submodule.mem_span_singleton_self _))
  have h2:x 2=0:=by
    rw [h1,neg_zero,zero_smul,zero_add] at hvw
    exact (smul_eq_zero.mp hvw).resolve_right hv
  exact hx (funext fun j=>by fin_cases j <;> assumption)

theorem rank_four_matched_chain (e:F→+*L) (r:Fin 7→Fin 3→F)
    (hRank:(movingHankel6 r).rank=4)
    (hNo:∀a:Fin 2→L,∀v:Fin 3→L,a≠0→v≠0→shortRuling a v∉ShortKernel (mapHankelRows e r)):
    ∃ c0 c1 c2:Fin 3→F,
      shortPairVector c0 c1∈ShortKernel r∧shortPairVector c1 c2∈ShortKernel r∧
      (chainRightGauge c0 c1 c2).det≠0 := by
  let J:=ShortKernel r
  let J':=ShortKernel (mapHankelRows e r)
  have hJ:Module.finrank F J=2:=by
    have hh:=(movingHankel6 r).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
    change Module.finrank F ((movingHankel6 r).mulVecLin.ker)=2
    omega
  have hJ':Module.finrank L J'=2:=(mapped_short_kernel_rank e r).symm.trans hJ
  haveI : Nontrivial J := Module.finrank_pos_iff.mp (by omega:0<Module.finrank F J)
  haveI : Nontrivial J' := Module.finrank_pos_iff.mp (by omega:0<Module.finrank L J')
  have hp:=pure_short_rows_injective (mapHankelRows e r) hNo
  have hr':(shortRow (mapHankelRows e r) 0).range≠(shortRow (mapHankelRows e r) 1).range:=binary_pencil_range_ne _ _ hp
  have hr:=short_range_distinct_descends e r hr'
  have hfull:=pure_short_rows_injective r (mapped_short_pure_descends e r hNo)
  let A:=shortRow r 0
  let B:=shortRow r 1
  obtain ⟨v,w,hv,hw,he,hBw⟩:=rational_binary_pencil_chain A B hJ
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) hfull hr
  have hA:Function.Injective A:=by simpa [A] using hfull 1 0 (Or.inl one_ne_zero)
  refine ⟨A v,A w,B w,?_,?_,chainRightGauge_det_nonzero_generic A B hA v w hv hw hBw⟩
  · have hh:shortPairVector (A v) (A w)=v.val:=by
      rw [he]
      funext j
      rcases j with ⟨p,q⟩
      fin_cases p <;> simp [shortPairVector,A,B,shortRow]
    rw [hh]
    exact v.property
  · have hh:shortPairVector (A w) (B w)=w.val:=by
      funext j
      rcases j with ⟨p,q⟩
      fin_cases p <;> simp [shortPairVector,A,B,shortRow]
    rw [hh]
    exact w.property

set_option pp.fullNames true
#print axioms chainRightGauge_det_nonzero_generic
#print axioms rank_four_matched_chain
end M3Integration
