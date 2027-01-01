import BZeroModelPack
import BZeroFlattenGeneralPack
import BZeroFlattenSpecialPack
import BZeroFlattenLPack


/- SOURCE R09ZeroNativeGuards.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem eval_basis_test (U:Bank9 K) (i:Fin 9) (a:Fin 6):testEval U (e6 a) i=U i a:=by
  change (∑j:Fin 6,U i j*e6 a j)=U i a
  rw [Finset.sum_eq_single a]
  · simp [e6]
  · intro j _ hj
    simp [e6,Ne.symm hj]
  · simp

theorem e6_mem_testR (a:Fin 6) (ha:a=0∨a=3):e6 (K:=K) a∈testR:=by
  rcases ha with rfl|rfl <;>simp [mem_testR,lineR,e6]

theorem testS_span_eq: testS (K:=K)=Submodule.span K (Set.range (fun a:Fin 3=>e6 (Fin.castAdd 3 a))) :=by
  rw [testS,coordSpace_eq_span_basis]
  congr 1
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    have ha:a.val.val<3:=by
      have hh : ∀j:Fin 6,j∈({0,1,2}:Finset (Fin 6))→j.val<3:=by decide
      exact hh a.val a.property
    refine ⟨⟨a.val.val,ha⟩,?_⟩
    congr 1
  · rintro ⟨a,rfl⟩
    have ha:Fin.castAdd 3 a∈({0,1,2}:Finset (Fin 6)):=by fin_cases a <;>decide
    exact ⟨⟨Fin.castAdd 3 a,ha⟩,rfl⟩

theorem testL_span_eq: testL (K:=K)=Submodule.span K (Set.range (fun a:Fin 2=>e6 (Fin.castAdd 4 a))) :=by
  rw [testL,coordSpace_eq_span_basis]
  congr 1
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    have ha:a.val.val<2:=by
      have hh : ∀j:Fin 6,j∈({0,1}:Finset (Fin 6))→j.val<2:=by decide
      exact hh a.val a.property
    refine ⟨⟨a.val.val,ha⟩,?_⟩
    congr 1
  · rintro ⟨a,rfl⟩
    have ha:Fin.castAdd 4 a∈({0,1}:Finset (Fin 6)):=by fin_cases a <;>decide
    exact ⟨⟨Fin.castAdd 4 a,ha⟩,rfl⟩

theorem zeroSlice_Simage_rank (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):6≤Module.finrank K (testImage (zeroSliceLM p q r) testS):=by
  rw [testS_span_eq,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  change 6≤(zeroSFlatten p q r).rank
  by_cases hp1:p=1
  · subst p;exact zeroFlatSpecial_rank q r hq hr
  · exact zeroFlatGeneral_rank p q r hp hq hr hp1

theorem zeroSlice_Limage_rank (q r:K) (hq:q≠0) (hr:r≠0):4≤Module.finrank K (testImage (zeroSliceLM 1 q r) testL):=by
  rw [testL_span_eq,testImage_span_eq_stack,Matrix.finrank_span_range_col]
  have he:stackSlice (zeroSliceLM 1 q r) (fun a:Fin 2=>e6 (Fin.castAdd 4 a))=zeroLFlatten q r:=by
    ext i ac
    congr 1
  rw [he]
  exact zeroFlatL_rank q r hq hr

theorem zeroSlice_pairPlane (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (U:Bank9 K)
    (hR:6≤(bankSupp (testCode U testR)).card):pairPlaneRule U (zeroSliceLM p q r):=by
  intro x y hx hy hind hx2 hy2 hz2
  have hX:zeroClass p q x:=zeroRankClass_of_rank_le_two p q r _ _ _ _ _ _ hp hq hr hx2
  have hY:zeroClass p q y:=zeroRankClass_of_rank_le_two p q r _ _ _ _ _ _ hp hq hr hy2
  have hZ:zeroClass p q (x+y):=zeroRankClass_of_rank_le_two p q r _ _ _ _ _ _ hp hq hr hz2
  rcases zeroClass_three_collinear p q hp x y hX hY hZ hx hy hind with h|h
  · exact ⟨testR,testR_dim,(mem_testR x).mpr h.1,(mem_testR y).mpr h.2,Or.inl (by omega)⟩
  · obtain ⟨rfl,hxL,hyL⟩:=h
    exact ⟨testL,testL_dim,(mem_testL x).mpr hxL,(mem_testL y).mpr hyL,Or.inr (zeroSlice_Limage_rank q r hq hr)⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroSlice_pairPlane
