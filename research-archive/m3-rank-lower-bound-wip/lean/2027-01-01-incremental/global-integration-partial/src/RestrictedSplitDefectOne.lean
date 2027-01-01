import RestrictedSplitLow

/-! One extra active label beyond native split rank yields one
literal common projected column, or no defect. No arbitrary
scheme or quotient bundle is used. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem restrictedSplitLift_fibre_mem
    (E:Submodule K (Matrix P S K)) (v:P×Q×S→K)
    (hv:v∈(restrictedSplitLift (Q:=Q) E).range) (q:Q) :
    (fun p s=>v (p,q,s):Matrix P S K)∈E := by
  obtain ⟨F,rfl⟩:=hv
  exact (F q).property

theorem restricted_split_low_defect_one
    (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G:Finset I) (hG:supported T G E)
    (a:I→P→K) (b:I→Q→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (hcard:G.card≤Fintype.card Q*Module.finrank K E+1) :
    (∀ i∈G,∀ q:Q,Matrix.vecMulVec (a i) (fun s=>T.V i q s)∈E) ∨
    (∃ j∈G,∃ k:I→K,
      (∃ q:Q,Matrix.vecMulVec (a j) (fun s=>T.V j q s)∉E) ∧
      ∀ i∈G,∀ q:Q,
        Matrix.vecMulVec (a i) (fun s=>T.V i q s)-k i • Matrix.vecMulVec (a j) (fun s=>T.V j q s)∈E) := by
  classical
  let H:Submodule K (P×Q×S→K):=(restrictedSplitLift (Q:=Q) E).range
  let L:=Submodule.span K (Set.range fun i:{i // i∈G}=>splitLowColumn T a i.val)
  have hHL:H≤L:=restricted_split_low_inclusion T hT E G hG a b hU
  let f:L→ₗ[K] ((P×Q×S→K)⧸H):=H.mkQ.domRestrict L
  have hker:Module.finrank K f.ker=Module.finrank K H := by
    let g:f.ker→ₗ[K](P×Q×S→K):=L.subtype.comp (Submodule.subtype f.ker)
    have hgi:Function.Injective g:=Subtype.val_injective.comp Subtype.val_injective
    have hgr:g.range=H := by
      ext v
      constructor
      · rintro ⟨z,rfl⟩
        have hz:z.val.val∈H.mkQ.ker:=z.property
        rwa [Submodule.ker_mkQ] at hz
      · intro hv
        let z:L:=⟨v,hHL hv⟩
        have hz:z∈f.ker:=by
          change v∈H.mkQ.ker
          rw [Submodule.ker_mkQ]
          exact hv
        exact ⟨⟨z,hz⟩,rfl⟩
    calc
      Module.finrank K f.ker=Module.finrank K g.range := (LinearEquiv.ofInjective g hgi).finrank_eq
      _=Module.finrank K H := congrArg (fun S:Submodule K (P×Q×S→K)=>Module.finrank K S) hgr
  have hProj:Module.finrank K (L.map H.mkQ)≤1 := by
    have hl:=LinearMap.finrank_range_add_finrank_ker f
    rw [hker,show f.range=L.map H.mkQ from LinearMap.range_domRestrict _ _] at hl
    have hH:Module.finrank K H=Fintype.card Q*Module.finrank K E:=restrictedSplitLift_rank (Q:=Q) E
    rw [hH] at hl
    have hL:=finrank_range_le_card (R:=K) (fun i:{i // i∈G}=>splitLowColumn T a i.val)
    rw [Fintype.card_coe] at hL
    change Module.finrank K L≤G.card at hL
    omega
  by_cases hall:∀ i∈G,splitLowColumn T a i∈H
  · left
    intro i hi q
    exact restrictedSplitLift_fibre_mem E (splitLowColumn T a i) (hall i hi) q
  · right
    push_neg at hall
    obtain ⟨j,hj,hjH⟩:=hall
    have hj0:H.mkQ (splitLowColumn T a j)≠0 := by
      intro h;apply hjH
      have hh:splitLowColumn T a j∈H.mkQ.ker:=h
      rwa [Submodule.ker_mkQ] at hh
    have hjL:H.mkQ (splitLowColumn T a j)∈L.map H.mkQ :=
      ⟨_,Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩,rfl⟩
    have hspan:K∙H.mkQ (splitLowColumn T a j)=L.map H.mkQ := by
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hjL)
      rw [finrank_span_singleton hj0]
      exact hProj
    have hex(i:I)(hi:i∈G):∃ k:K,splitLowColumn T a i-k • splitLowColumn T a j∈H := by
      have hh:H.mkQ (splitLowColumn T a i)∈L.map H.mkQ:=⟨_,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
      rw [←hspan] at hh
      obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp hh
      refine ⟨k,?_⟩
      rw [←Submodule.ker_mkQ H,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
      exact hk.symm
    let k:I→K:=fun i=>if hi:i∈G then Classical.choose (hex i hi) else 0
    refine ⟨j,hj,k,?_ ,?_⟩
    · by_contra! h
      apply hjH
      let F:Q→E:=fun q=>⟨Matrix.vecMulVec (a j) (fun s=>T.V j q s),h q⟩
      exact ⟨F,rfl⟩
    · intro i hi q
      have hh:splitLowColumn T a i-k i • splitLowColumn T a j∈H := by
        change splitLowColumn T a i-(if hi':i∈G then Classical.choose (hex i hi') else 0) • splitLowColumn T a j∈H
        rw [dif_pos hi]
        exact Classical.choose_spec (hex i hi)
      exact restrictedSplitLift_fibre_mem E _ hh q

#print axioms restricted_split_low_defect_one
end M3Integration
