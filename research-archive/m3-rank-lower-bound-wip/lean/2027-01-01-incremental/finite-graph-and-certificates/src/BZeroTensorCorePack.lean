import BZeroAlgebraPack
import BCodeCorePack
import MMRank.ResidualRayOutputBudget


/- SOURCE R09TestBasis.lean -/
namespace M3Graph.R09Loc
def e6 {K:Type*} [Field K] (a b:Fin 6):K:=if a=b then 1 else 0
end M3Graph.R09Loc

/- SOURCE R09TensorCode.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
abbrev Bank9 (K:Type*):=Fin 9→Fin 6→K
def testEval (U:Bank9 K):(Test6 K)→ₗ[K](Fin 9→K):=Matrix.mulVecLin (U:Matrix (Fin 9) (Fin 6) K)
def fullCode (U:Bank9 K):Submodule K (Fin 9→K):=(testEval U).range
def testCode (U:Bank9 K) (P:Submodule K (Test6 K)):Submodule K (Fin 9→K):=P.map (testEval U)
def coordSpace (L:Finset (Fin 6)):Submodule K (Test6 K):=MMRank.supportedCoordinates (↑L:Set (Fin 6))
def testS:Submodule K (Test6 K):=coordSpace {0,1,2}
def testR:Submodule K (Test6 K):=coordSpace {0,3}
def testL:Submodule K (Test6 K):=coordSpace {0,1}

theorem mem_coordSpace (L:Finset (Fin 6)) (x:Test6 K):x∈coordSpace L↔∀i∉L,x i=0:=by simp [coordSpace]
theorem mem_testR (x:Test6 K):x∈testR↔lineR x:=by
  rw [testR,mem_coordSpace,lineR]
  constructor
  · intro h;exact ⟨h 1 (by decide),h 2 (by decide),h 4 (by decide),h 5 (by decide)⟩
  · intro h i hi;fin_cases i <;>simp_all

theorem mem_testL (x:Test6 K):x∈testL↔lineL x:=by
  rw [testL,mem_coordSpace,lineL]
  constructor
  · intro h;exact ⟨h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)⟩
  · intro h i hi;fin_cases i <;>simp_all

theorem mem_testS (x:Test6 K):x∈testS↔x 3=0∧x 4=0∧x 5=0:=by
  rw [testS,mem_coordSpace]
  constructor
  · intro h;exact ⟨h 3 (by decide),h 4 (by decide),h 5 (by decide)⟩
  · intro h i hi;fin_cases i <;>simp_all

theorem coordSpace_dim (L:Finset (Fin 6)):Module.finrank K (coordSpace (K:=K) L)=L.card:=by
  have he:coordSpace (K:=K) L=codeSection (⊤:Submodule K (Test6 K)) L:=by
    ext x;rw [mem_coordSpace,mem_codeSection];simp
  rw [he,codeSection_eq_image_extend,Submodule.comap_top]
  rw [←(Submodule.equivMapOfInjective (wordExtend L) (wordExtend_injective L) ⊤).finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card]

theorem testS_dim:Module.finrank K (testS (K:=K))=3:=by rw [testS,coordSpace_dim];decide
theorem testR_dim:Module.finrank K (testR (K:=K))=2:=by rw [testR,coordSpace_dim];decide
theorem testL_dim:Module.finrank K (testL (K:=K))=2:=by rw [testL,coordSpace_dim];decide

theorem testCode_le (U:Bank9 K) (P:Submodule K (Test6 K)):testCode U P≤fullCode U:=by rintro _ ⟨x,hx,rfl⟩;exact ⟨x,rfl⟩

def literalSpan (V:Bank9 K) (L:Finset (Fin 9)):Submodule K (Test6 K):=Submodule.span K (V '' (↑L:Set (Fin 9)))

theorem literalSpan_restrictDim (V:Bank9 K) (L:Finset (Fin 9)):
    Module.finrank K (literalSpan V L)=Module.finrank K (codeRestrict (fullCode V) L):=by
  let M:Matrix L (Fin 6) K:=fun i a=>V i.val a
  have he:(supportRestrict L).comp (testEval V)=M.mulVecLin:=by apply LinearMap.ext;intro x;funext i;rfl
  have hR:codeRestrict (fullCode V) L=M.mulVecLin.range:=by
    rw [codeRestrict,fullCode,←LinearMap.range_comp,he]
  have hS:literalSpan V L=Submodule.span K (Set.range M.row):=by
    unfold literalSpan
    congr 1
    ext y;constructor
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
  rw [hR,hS,Matrix.finrank_range_mulVecLin,Matrix.finrank_span_range_row]

theorem literalSpan_dim_le (V:Bank9 K) (L:Finset (Fin 9)):Module.finrank K (literalSpan V L)≤L.card:=by
  rw [literalSpan_restrictDim]
  exact codeRestrict_dim_le _ _

structure SliceModel (U V W:Bank9 K) (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K):Prop where
  exactSlice:∀x b c,M x b c=∑i:Fin 9,testEval U x i*V i b*W i c

def testImage (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) (P:Submodule K (Test6 K)):Submodule K (Test6 K):=
  Submodule.span K (Set.range (fun ac:P×Fin 6=> (M ac.1.val).col ac.2))

theorem testImage_le_literal (U V W:Bank9 K) (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K)
    (h:SliceModel U V W M) (P:Submodule K (Test6 K)) (L:Finset (Fin 9))
    (hL:∀x∈P,wordSupp (testEval U x)⊆L):testImage M P≤literalSpan V L:=by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,c⟩,rfl⟩
  have he:(M x.val).col c=∑i∈L,(testEval U x.val i*W i c)•V i:=by
    funext b
    simp only [Matrix.col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h.exactSlice]
    rw [←Finset.sum_subset (Finset.subset_univ L) (f:=fun i:Fin 9=>testEval U x.val i*V i b*W i c)]
    · apply Finset.sum_congr rfl
      intro i hi;ring
    · intro i _ hi
      have hz:testEval U x.val i=0:=by
        by_contra hn
        exact hi (hL x.val x.property ((mem_wordSupp _ _).mpr hn))
      simp [hz]
  change (M x.val).col c ∈ literalSpan V L
  rw [he]
  apply Submodule.sum_mem
  intro i hi
  exact (literalSpan V L).smul_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem slice_rank_le_restrict (U V W:Bank9 K) (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K)
    (h:SliceModel U V W M) (x:Test6 K) (L:Finset (Fin 9)) (hL:wordSupp (testEval U x)⊆L):
    (M x).rank≤Module.finrank K (codeRestrict (fullCode V) L):=by
  have hle:testImage M (K∙x)≤literalSpan V L:=by
    apply testImage_le_literal U V W M h _ _
    intro y hy
    obtain ⟨lam,rfl⟩:=Submodule.mem_span_singleton.mp hy
    intro i hi
    by_contra hn
    have hz:testEval U x i=0:=by by_contra he;exact hn (hL ((mem_wordSupp _ _).mpr he))
    exact (mem_wordSupp _ _).mp hi (by simp [map_smul,Pi.smul_apply,hz])
  have hcol:Submodule.span K (Set.range (M x).col)≤testImage M (K∙x):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨(⟨x,Submodule.mem_span_singleton_self _⟩,i),rfl⟩
  have hd:=Submodule.finrank_mono (hcol.trans hle)
  rw [Matrix.finrank_span_range_col,literalSpan_restrictDim] at hd
  exact hd

theorem slice_rank_le_wordSupp (U V W:Bank9 K) (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K)
    (h:SliceModel U V W M) (x:Test6 K):
    (M x).rank≤(wordSupp (testEval U x)).card:=
  (slice_rank_le_restrict U V W M h x _ (by intro i hi;exact hi)).trans (codeRestrict_dim_le _ _)

theorem SliceModel.injective {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (hn:∀x,(M x).rank≤1→x=0):Function.Injective (testEval U):=by
  intro x y he
  have hz:testEval U (x-y)=0:=by simp [map_sub,he]
  have hM:=slice_rank_le_wordSupp U V W M h (x-y)
  rw [hz] at hM
  have h0:wordSupp (0:Fin 9→K)=∅:=by ext i;simp [wordSupp]
  rw [h0,Finset.card_empty] at hM
  exact sub_eq_zero.mp (hn (x-y) (hM.trans (by decide)))

theorem SliceModel.noOne_on {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (P:Submodule K (Test6 K)) (hn:∀x∈P,(M x).rank≤1→x=0):NoOne (testCode U P):=by
  rintro _ ⟨x,hx,rfl⟩ h0
  by_contra hh
  have hr:=slice_rank_le_wordSupp U V W M h x
  have hx0:=hn x hx (by omega)
  exact h0 (by rw [hx0,map_zero])

theorem SliceModel.noOne_full {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (hn:∀x,(M x).rank≤1→x=0):NoOne (fullCode U):=by
  have h0:=h.noOne_on ⊤ (fun x _ hx=>hn x hx)
  simpa [testCode,fullCode,Submodule.map_top] using h0

theorem model_plane_span (P:Submodule K (Test6 K)) (hP:Module.finrank K P=2)
    (x y:Test6 K) (hx:x∈P) (hy:y∈P) (hx0:x≠0) (hind:∀lam:K,y≠lam•x):K∙x⊔K∙y=P:=by
  have he:y∉K∙x:=by
    intro h
    obtain ⟨lam,hlam⟩:=Submodule.mem_span_singleton.mp h
    exact hind lam hlam.symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))
  rw [Submodule.finrank_sup_span_singleton he,finrank_span_singleton hx0,hP]

theorem span_of_small_tests (U:Bank9 K) (L:Finset (Fin 9)) (x y:Test6 K)
    (hx:wordSupp (testEval U x)⊆L) (hy:wordSupp (testEval U y)⊆L):
    ∀z∈K∙x⊔K∙y,wordSupp (testEval U z)⊆L:=by
  intro z hz i hi
  by_contra hn
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hz
  obtain ⟨lam,rfl⟩:=Submodule.mem_span_singleton.mp ha
  obtain ⟨μ,rfl⟩:=Submodule.mem_span_singleton.mp hb
  have hx0:testEval U x i=0:=by by_contra he;exact hn (hx ((mem_wordSupp _ _).mpr he))
  have hy0:testEval U y i=0:=by by_contra he;exact hn (hy ((mem_wordSupp _ _).mpr he))
  exact (mem_wordSupp _ _).mp hi (by simp [map_add,map_smul,Pi.add_apply,Pi.smul_apply,hx0,hy0])
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literalSpan_restrictDim
#print axioms M3Graph.R09Loc.testImage_le_literal
#print axioms M3Graph.R09Loc.SliceModel.injective

/- SOURCE R09ImageSpace.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def sliceColumn (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) (j:Fin 6):(Test6 K)→ₗ[K] Test6 K where
  toFun x:=(M x).col j
  map_add' x y:=by funext i;simp [Matrix.col_apply,map_add]
  map_smul' lam x:=by funext i;simp [Matrix.col_apply,map_smul]

def stackSlice {J:Type*} (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) (u:J→Test6 K):Matrix (Fin 6) (J×Fin 6) K:=fun i ac=>M (u ac.1) i ac.2

theorem testImage_span_eq_stack {J:Type*} (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) (u:J→Test6 K):
    testImage M (Submodule.span K (Set.range u))=Submodule.span K (Set.range (stackSlice M u).col):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,c⟩,rfl⟩
    let L:=Submodule.span K (Set.range (stackSlice M u).col)
    have he: (Submodule.span K (Set.range u)).map (sliceColumn M c)≤L:=by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨v,⟨i,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨(i,c),rfl⟩
    exact he ⟨x.val,x.property,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,c⟩,rfl⟩
    exact Submodule.subset_span ⟨(⟨u i,Submodule.subset_span ⟨i,rfl⟩⟩,c),rfl⟩

theorem testImage_mono (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) {P Q:Submodule K (Test6 K)} (h:P≤Q):testImage M P≤testImage M Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,c⟩,rfl⟩
  exact Submodule.subset_span ⟨(⟨x.val,h x.property⟩,c),rfl⟩

theorem testImage_sup (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K) (P Q:Submodule K (Test6 K)):
    testImage M (P⊔Q)=testImage M P⊔testImage M Q:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,c⟩,rfl⟩
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp x.property
    have he:(M x.val).col c=(M a).col c+(M b).col c:=by
      rw [←hab,map_add]
      rfl
    change (M x.val).col c ∈ testImage M P ⊔ testImage M Q
    rw [he]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨(⟨a,ha⟩,c),rfl⟩) (Submodule.subset_span ⟨(⟨b,hb⟩,c),rfl⟩)
  · exact sup_le (testImage_mono M le_sup_left) (testImage_mono M le_sup_right)

theorem coordSpace_eq_span_basis (L:Finset (Fin 6)):
    coordSpace (K:=K) L=Submodule.span K (Set.range (fun i:L=>e6 i.val)):=by
  rw [coordSpace,MMRank.supportedCoordinates_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,by funext j;simp [e6,Pi.single_apply,eq_comm]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,by funext j;simp [e6,Pi.single_apply,eq_comm]⟩

/-- Rank-two geometry enters as a true plane theorem. For every collinear
triple of distinct rank-two rays the containing plane has either four
active terms or a four-dimensional native image. -/
def pairPlaneRule (U:Bank9 K) (M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K):Prop:=
  ∀x y:Test6 K,x≠0→y≠0→(∀lam:K,y≠lam•x)→(M x).rank≤2→(M y).rank≤2→(M (x+y)).rank≤2→
    ∃P:Submodule K (Test6 K),Module.finrank K P=2∧x∈P∧y∈P∧
      (4≤(bankSupp (testCode U P)).card∨4≤Module.finrank K (testImage M P))

theorem SliceModel.noTwo_from_pairPlane {U V W:Bank9 K} {M:(Test6 K)→ₗ[K] Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (hn:∀x,(M x).rank≤1→x=0) (hg:pairPlaneRule U M):NoTwoThree (fullCode U):=by
  classical
  intro L hL
  by_contra hnL
  obtain ⟨g⟩:=twoDim_section_triple_pairs (fullCode U) (h.noOne_full hn) L hL (by omega)
  obtain ⟨x,hx⟩:=g.hx
  obtain ⟨y,hy⟩:=g.hy
  have hx0:x≠0:=by intro he;exact g.x0 (by rw [←hx,he,map_zero])
  have hy0:y≠0:=by intro he;exact g.y0 (by rw [←hy,he,map_zero])
  have hind:∀lam:K,y≠lam•x:=by
    intro lam he
    apply g.independent lam
    rw [←hy,←hx,he,map_smul]
  have hxrank: (M x).rank≤2:=by have hh:=slice_rank_le_wordSupp U V W M h x;rw [hx] at hh;exact hh.trans g.xSmall
  have hyrank: (M y).rank≤2:=by have hh:=slice_rank_le_wordSupp U V W M h y;rw [hy] at hh;exact hh.trans g.ySmall
  have hsumrank:(M (x+y)).rank≤2:=by
    have hh:=slice_rank_le_wordSupp U V W M h (x+y)
    simp only [map_add,hx,hy] at hh
    simpa only [map_add] using hh.trans g.sumSmall
  obtain ⟨P,hP,hxP,hyP,hbad⟩:=hg x y hx0 hy0 hind hxrank hyrank hsumrank
  have hPspan:=model_plane_span P hP x y hxP hyP hx0 hind
  have hxs:wordSupp (testEval U x)⊆L:=hx.symm ▸ g.xSupp
  have hys:wordSupp (testEval U y)⊆L:=hy.symm ▸ g.ySupp
  have hz:∀z∈P,wordSupp (testEval U z)⊆L:=by rw [←hPspan];exact span_of_small_tests U L x y hxs hys
  rcases hbad with hbad|hbad
  · have hsub:bankSupp (testCode U P)⊆L:=by
      intro i hi
      obtain ⟨_,⟨z,hzP,rfl⟩,hzi⟩:=(mem_bankSupp _ i).mp hi
      exact hz z hzP ((mem_wordSupp _ _).mpr hzi)
    have hh:=Finset.card_le_card hsub
    omega
  · have hh:=Submodule.finrank_mono (testImage_le_literal U V W M h P L hz)
    have hv:=literalSpan_dim_le V L
    omega

theorem noTwoThree_submodule {P Q:Submodule K (Fin 9→K)} (hPQ:P≤Q) (hQ:NoTwoThree Q):NoTwoThree P:=by
  intro L hL
  apply le_trans (Submodule.finrank_mono ?_) (hQ L hL)
  intro x hx
  obtain ⟨hx,hz⟩:=(mem_codeSection P _ x).mp hx
  exact (mem_codeSection Q _ x).mpr ⟨hPQ hx,hz⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.testImage_span_eq_stack
#print axioms M3Graph.R09Loc.SliceModel.noTwo_from_pairPlane
