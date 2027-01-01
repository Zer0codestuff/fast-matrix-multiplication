import BMixedTransferPack
import BMixedFlattenAPack
import BMixedFlattenBPack
import BMixedFlattenLpPack
import BMixedFlattenUAPack
import BMixedFlattenUBLowerPack


/- SOURCE R09MixedImageGuards.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def mixedUPlaneB:Submodule K (Test6 K):=coordSpace {1,2}
def testLp (p:K):Submodule K (Test6 K):=Submodule.span K (Set.range (mixedLpBasis p))

theorem mixedUPlaneB_dim:Module.finrank K (mixedUPlaneB (K:=K))=2:=by rw [mixedUPlaneB,coordSpace_dim];decide

theorem mixedUPlaneB_le: mixedUPlaneB (K:=K)≤testS:=by
  intro x hx
  have hh:=(mem_coordSpace {1,2} x).mp hx
  exact (mem_testS x).mpr ⟨hh 3 (by decide),hh 4 (by decide),hh 5 (by decide)⟩

theorem mixedUPlaneA_le:testL (K:=K)≤testS:=by
  intro x hx
  have hh:=(mem_testL x).mp hx
  exact (mem_testS x).mpr hh.2

theorem mixedUPlaneB_span: mixedUPlaneB (K:=K)=Submodule.span K (Set.range (fun a:Fin 2=>e6 ((Fin.castAdd 4 a)+1))) :=by
  rw [mixedUPlaneB,coordSpace_eq_span_basis]
  congr 1
  ext y;constructor
  · rintro ⟨a,rfl⟩
    have he:a.val=1∨a.val=2:=by
      have hh:∀j:Fin 6,j∈({1,2}:Finset (Fin 6))→j=1∨j=2:=by decide
      exact hh a.val a.property
    rcases he with he|he
    · exact ⟨0,by change e6 (K:=K) 1=e6 a.val;rw [he]⟩
    · exact ⟨1,by change e6 (K:=K) 2=e6 a.val;rw [he]⟩
  · rintro ⟨a,rfl⟩
    have ha:(Fin.castAdd 4 a)+1∈({1,2}:Finset (Fin 6)):=by fin_cases a <;>decide
    exact ⟨⟨(Fin.castAdd 4 a)+1,ha⟩,rfl⟩

theorem testLp_dim (p:K):Module.finrank K (testLp p)=2:=by
  have hLI:LinearIndependent K (mixedLpBasis p):=by
    rw [Fintype.linearIndependent_iff]
    intro u hu i
    have h0:=congrFun hu (0:Fin 6)
    have h1:=congrFun hu (1:Fin 6)
    fin_cases i
    · simpa [mixedLpBasis,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h0
    · simpa [mixedLpBasis,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h1
  rw [testLp,finrank_span_eq_card hLI,Fintype.card_fin]

theorem lineLp_mem (p:K) (x:Test6 K) (h:lineLp p x):x∈testLp p:=by
  have he:x=x 0•mixedLpBasis p 0+x 1•mixedLpBasis p 1:=by
    funext i;fin_cases i <;>simp [mixedLpBasis,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h.1,h.2.1,h.2.2.1,h.2.2.2,mul_comm]
  rw [he]
  exact (testLp p).add_mem ((testLp p).smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)) ((testLp p).smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))

theorem mixedA_Simage (q r:K) (hq:q≠0) (hr:r≠0) (hq1:q≠1) (hr1:r≠1):
    6≤Module.finrank K (testImage (mixedSliceA q r) testS):=by
  rw [testS_span_eq,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  exact mixedFlatA_rank q r hq hr hq1 hr1

theorem mixedB_Simage (q r:K) (hq:q≠0) (hr:r≠0) (hq1:q≠1) (hr1:r≠1):
    6≤Module.finrank K (testImage (mixedSliceB q r) testS):=by
  rw [testS_span_eq,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  exact mixedFlatB_rank q r hq hr hq1 hr1

theorem mixedA_Uimage (q r:K) (hq:q≠0) (hr:r≠0):Module.finrank K (testImage (mixedSliceA q r) testL)=4:=by
  rw [testL_span_eq,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  change (mixedUFlattenA q r).rank=4
  have he:mixedUFlattenA q r=zeroLFlatten q r:=by
    ext i ac;rcases ac with ⟨a,c⟩;fin_cases a <;>simp [mixedUFlattenA,zeroLFlatten,zeroSFlatten,stackSlice,mixedSliceA,mixedMatrixA,zeroMatrix,e6]
  exact le_antisymm (mixedFlatUA_upper q r hq hr) (he.symm ▸ zeroFlatL_rank q r hq hr)

theorem mixedB_Uimage (q r:K) (hq:q≠0) (hr:r≠0):Module.finrank K (testImage (mixedSliceB q r) mixedUPlaneB)=4:=by
  rw [mixedUPlaneB_span,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  exact le_antisymm (mixedFlatUB_upper q r hq hr) (mixedFlatUB_lower q r hq hr)

theorem mixedC_Lpimage (q r:K) (hq:q≠0) (hr:r≠0):4≤Module.finrank K (testImage (mixedSliceC r q) (testLp r)):=by
  rw [testLp,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  exact mixedFlatLp_rank q r hq hr

theorem mixedB_pairPlane (p q:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1) (U:Bank9 K):pairPlaneRule U (mixedSliceB p q):=by
  intro x y hx hy hind hx2 hy2 hz2
  exact False.elim (mixedB_no_three_collinear p q hp x y
    (mixedB_rank_class p q _ _ _ _ _ _ hp hq hp1 hq1 hx2)
    (mixedB_rank_class p q _ _ _ _ _ _ hp hq hp1 hq1 hy2)
    (mixedB_rank_class p q _ _ _ _ _ _ hp hq hp1 hq1 hz2) hx hy hind)

theorem mixedC_pairPlane (q r:K) (hq:q≠0) (hr:r≠0) (hq1:q≠1) (hr1:r≠1) (U:Bank9 K)
    (hR:6≤(bankSupp (testCode U testR)).card):pairPlaneRule U (mixedSliceC r q):=by
  intro x y hx hy hind hx2 hy2 hz2
  have hX:mixedCClass r x:=mixedC_rank_class r q _ _ _ _ _ _ hr hq hr1 hq1 hx2
  have hY:mixedCClass r y:=mixedC_rank_class r q _ _ _ _ _ _ hr hq hr1 hq1 hy2
  have hZ:mixedCClass r (x+y):=mixedC_rank_class r q _ _ _ _ _ _ hr hq hr1 hq1 hz2
  rcases mixedC_three_collinear r x y hX hY hZ hx hy hind with h|h
  · exact ⟨testR,testR_dim,(mem_testR x).mpr h.1,(mem_testR y).mpr h.2,Or.inl (by omega)⟩
  · exact ⟨testLp r,testLp_dim r,lineLp_mem r x h.1,lineLp_mem r y h.2,Or.inr (mixedC_Lpimage q r hq hr)⟩

/-- The two-dimensional unchanged plane and six-dimensional full S image
exclude every 2-plane of S supported on at most three terms. The actual
rank-two native slice lower bound is used at the nonzero intersection. -/
theorem SliceModel.noTwoS_from_unchanged {U V W:Bank9 K} {M:Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (P Q:Submodule K (Test6 K)) (hP:Module.finrank K P=3)
    (hQ:Module.finrank K Q=2) (hQP:Q≤P) (hPimage:6≤Module.finrank K (testImage M P))
    (hQimage:Module.finrank K (testImage M Q)=4) (hn:∀x∈P,(M x).rank≤1→x=0):NoTwoThree (testCode U P):=by
  classical
  intro L hL
  by_contra hnL
  obtain ⟨g⟩:=twoDim_section_triple_pairs (testCode U P) (h.noOne_on P hn) L hL (by omega)
  obtain ⟨x,hx,hxe⟩:=g.hx
  obtain ⟨y,hy,hye⟩:=g.hy
  have hx0:x≠0:=by intro he;exact g.x0 (by rw [←hxe,he,map_zero])
  have hind:∀lam:K,y≠lam•x:=by
    intro lam he;apply g.independent lam;rw [←hye,←hxe,he,map_smul]
  let W0:Submodule K (Test6 K):=K∙x⊔K∙y
  have hWle:W0≤P:=sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have hW:Module.finrank K W0=2:=by
    have hh:y∉K∙x:=by intro hn';obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hn';exact hind a ha.symm
    change Module.finrank K (K∙x⊔K∙y : Submodule K (Test6 K))=2
    rw [Submodule.finrank_sup_span_singleton hh,finrank_span_singleton hx0]
  have hxs:wordSupp (testEval U x)⊆L:=hxe.symm ▸ g.xSupp
  have hys:wordSupp (testEval U y)⊆L:=hye.symm ▸ g.ySupp
  have hWimage:Module.finrank K (testImage M W0)≤3:=
    ((Submodule.finrank_mono (testImage_le_literal U V W M h W0 L (span_of_small_tests U L x y hxs hys))).trans (literalSpan_dim_le V L)).trans hL
  have hnW:W0≠Q:=by intro he;rw [he,hQimage] at hWimage;omega
  have hsup:W0⊔Q≤P:=sup_le hWle hQP
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq W0 Q
  have hsupdim:=Submodule.finrank_mono hsup
  rw [hW,hQ] at hd
  have hinfdim:Module.finrank K (W0⊓Q : Submodule K (Test6 K))≤1:=by
    by_contra hn'
    have hle:W0⊓Q≤W0:=inf_le_left
    have he:W0⊓Q=W0:=Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hWQ:W0≤Q:=by rw [←he];exact inf_le_right
    exact hnW (Submodule.eq_of_le_of_finrank_le hWQ (by rw [hW,hQ]))
  have hsupEq:W0⊔Q=P:=Submodule.eq_of_le_of_finrank_le hsup (by omega)
  have hnb:W0⊓Q≠⊥:=by intro he;rw [he,finrank_bot] at hd;omega
  obtain ⟨z,hz,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hnb
  have hlow:2≤(M z).rank:=by by_contra hn';exact hz0 (hn z (hWle hz.1) (by omega))
  have hcol:Submodule.span K (Set.range (M z).col)≤testImage M W0⊓testImage M Q:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact ⟨Submodule.subset_span ⟨(⟨z,hz.1⟩,c),rfl⟩,Submodule.subset_span ⟨(⟨z,hz.2⟩,c),rfl⟩⟩
  have hinf:2≤Module.finrank K (testImage M W0⊓testImage M Q : Submodule K (Test6 K)):=hlow.trans (by simpa [Matrix.finrank_span_range_col] using Submodule.finrank_mono hcol)
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (testImage M W0) (testImage M Q)
  rw [←testImage_sup,hsupEq,hQimage] at hh
  omega
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.SliceModel.noTwoS_from_unchanged
