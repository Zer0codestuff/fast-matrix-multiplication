import BZeroNativeGuardsPack


/- SOURCE R09SliceTransfer.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem SliceModel.mulVec_exact {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x z:Test6 K) (b:Fin 6):
    (M x).mulVec z b=∑i:Fin 9,(testEval U x i*testEval W z i)*V i b:=by
  change (∑c:Fin 6,M x b c*z c)=_
  simp only [h.exactSlice,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑c:Fin 6,testEval U x i*V i b*W i c*z c)=
    (testEval U x i*(∑c:Fin 6,W i c*z c))*V i b
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem SliceModel.dot_exact {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x y z:Test6 K):
    dotProduct (testEval U x*testEval W z) (testEval V y)=dotProduct ((M x).mulVec z) y:=by
  change (∑i:Fin 9,(testEval U x i*testEval W z i)*testEval V y i)=
    ∑b:Fin 6,(M x).mulVec z b*y b
  simp only [h.mulVec_exact,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (testEval U x i*testEval W z i)*(∑b:Fin 6,V i b*y b)=_
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem SliceModel.product_ann {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (P Q:Submodule K (Test6 K))
    (h0:∀x∈P,∀z∈Q,(M x).mulVec z=0):testCode U P*testCode W Q≤laneAnnihilator (fullCode V):=by
  intro w hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    apply (Submodule.mem_dualAnnihilator (dotLin (testEval U x*testEval W z))).mpr
    rintro _ ⟨y,rfl⟩
    change dotProduct (testEval U x*testEval W z) (testEval V y)=0
    rw [h.dot_exact,h0 x hx z hz]
    simp
  · intro a b ha hb;exact (laneAnnihilator (fullCode V)).add_mem ha hb

theorem slice_rank_le_prev_restrict {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x:Test6 K) (L:Finset (Fin 9)) (hL:wordSupp (testEval U x)⊆L):
    (M x).rank≤Module.finrank K (codeRestrict (fullCode W) L):=by
  classical
  rw [←Matrix.finrank_span_range_row,←literalSpan_restrictDim]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  have he:(M x).row b=∑i∈L,(testEval U x i*V i b)•W i:=by
    funext c
    simp only [Matrix.row_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h.exactSlice]
    rw [←Finset.sum_subset (Finset.subset_univ L) (f:=fun i:Fin 9=>testEval U x i*V i b*W i c)]
    intro i _ hi
    have hz:testEval U x i=0:=by by_contra hn;exact hi (hL ((mem_wordSupp _ _).mpr hn))
    simp [hz]
  rw [he]
  apply Submodule.sum_mem
  intro i hi
  exact (literalSpan W L).smul_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)

def bankSynthesis (V:Bank9 K) (L:Finset (Fin 9)):(L→K)→ₗ[K] Test6 K:=
  Matrix.mulVecLin (fun i j=>V j.val i :Matrix (Fin 6) L K)

theorem bankSynthesis_rank (V:Bank9 K) (L:Finset (Fin 9)):
    Module.finrank K (bankSynthesis V L).range=Module.finrank K (literalSpan V L):=by
  let A:Matrix (Fin 6) L K:=fun i j=>V j.val i
  change Module.finrank K A.mulVecLin.range=Module.finrank K (literalSpan V L)
  have he:Set.range A.col=V '' (↑L:Set (Fin 9)):=by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [Matrix.finrank_range_mulVecLin,←Matrix.finrank_span_range_col,he,literalSpan]

/-- A rank-two slice supported on exactly two terms cannot hide either
held factor under an annihilating test: the two literal held columns form
an injective synthesis map. -/
theorem SliceModel.two_term_ann {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (x z:Test6 K) (hx:2≤(M x).rank) (h2:(wordSupp (testEval U x)).card=2)
    (hz:(M x).mulVec z=0):testEval U x*testEval W z=0:=by
  classical
  let L:=wordSupp (testEval U x)
  let F:=bankSynthesis V L
  have hdim:Module.finrank K F.range=2:=by
    have hlow:=hx.trans (slice_rank_le_restrict U V W M h x L (fun i hi=>hi))
    rw [←literalSpan_restrictDim] at hlow
    have hup:=literalSpan_dim_le V L
    rw [←bankSynthesis_rank V L] at hlow hup
    change 2≤Module.finrank K F.range at hlow
    change Module.finrank K F.range≤L.card at hup
    change L.card=2 at h2
    omega
  have hinj:Function.Injective F:=by
    rw [←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero]
    have he:=LinearMap.finrank_range_add_finrank_ker F
    rw [hdim,Module.finrank_fintype_fun_eq_card] at he
    simp at he
    change L.card=2 at h2
    omega
  let a:L→K:=fun i=>testEval U x i.val*testEval W z i.val
  have he:F a=(M x).mulVec z:=by
    funext b
    rw [h.mulVec_exact]
    change (∑i:L,V i.val b*(testEval U x i.val*testEval W z i.val))=_
    rw [←Finset.sum_subset (Finset.subset_univ L) (f:=fun i:Fin 9=>(testEval U x i*testEval W z i)*V i b)]
    · rw [Finset.sum_subtype L (fun _=>Iff.rfl)]
      apply Finset.sum_congr rfl
      intro i hi;ring
    · intro i _ hi
      have h0:testEval U x i=0:=by by_contra hn;exact hi ((mem_wordSupp _ _).mpr hn)
      simp [h0]
  have ha:a=0:=hinj (by rw [he,hz,map_zero])
  funext i
  change testEval U x i*testEval W z i=0
  by_cases hi:i∈L
  · exact congrFun ha ⟨i,hi⟩
  · have h0:testEval U x i=0:=by by_contra hn;exact hi ((mem_wordSupp _ _).mpr hn)
    simp [h0]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.SliceModel.product_ann
#print axioms M3Graph.R09Loc.SliceModel.two_term_ann
