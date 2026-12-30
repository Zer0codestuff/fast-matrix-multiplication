import RawSwap730
import Weighted233AtomProducts
import PencilEndpointOther
/-! Correct choice of the dummy third Q axis: prefer a C2 solo in the
old B1 annihilator. Any such solo is outside the two old A axes. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233 M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem pair_range730 {X:Type*} (a b:X):Set.range (![a,b]:Fin 2→X)={a,b}:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem extend_two_axes730 {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (a b c:X) (hab:LinearIndependent K (![a,b]:Fin 2→X))
    (hc:c∉Submodule.span K ({a,b}:Set X)):
    LinearIndependent K (![a,b,c]:Fin 3→X):=by
  classical
  let H:=Submodule.span K ({a,b}:Set X)
  have hH:Module.finrank K H=2:=by
    change Module.finrank K (Submodule.span K ({a,b}:Set X))=2
    rw [←pair_range730 a b,finrank_span_eq_card hab,Fintype.card_fin]
  have he:Submodule.span K (Set.range (![a,b,c]:Fin 3→X))=H⊔K∙c:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact (show H≤H⊔K∙c from le_sup_left) (Submodule.subset_span (by simp))
      · exact (show H≤H⊔K∙c from le_sup_left) (Submodule.subset_span (by simp))
      · exact (show K∙c≤H⊔K∙c from le_sup_right) (Submodule.mem_span_singleton_self c)
    · apply sup_le
      · apply Submodule.span_le.mpr
        intro x hx
        simp at hx
        rcases hx with rfl|rfl
        · exact Submodule.subset_span ⟨0,rfl⟩
        · exact Submodule.subset_span ⟨1,rfl⟩
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact Submodule.subset_span ⟨2,rfl⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 3)=Module.finrank K (Submodule.span K (Set.range (![a,b,c]:Fin 3→X)))
  rw [Fintype.card_fin,he,Submodule.finrank_sup_span_singleton hc,hH]

structure C2Pair730 (R:Raw730 K) where
  d11 : Fin 3→K
  d12 : Fin 3→K
  h11 : R.T.V 11=Matrix.vecMulVec d11 (R.C.row 2)
  h12 : R.T.V 12=Matrix.vecMulVec d12 (R.C.row 2)
  hn11 : d11≠0
  hn12 : d12≠0
  hli : LinearIndependent K (![d11,d12]:Fin 2→Fin 3→K)
  hAnn11 : dotProduct (R.B.row 0) d11=0
  hAnn12 : dotProduct (R.B.row 0) d12=0

theorem C2Pair730_exists (R:Raw730 K):Nonempty (C2Pair730 R):=by
  classical
  let idx:Fin 3→Fin 21:=![0,11,12]
  have h3:(activeSlice R.T (Matrix.vecMulVec (R.C.col 2) (R.C.row 2))).card=3:=by
    rw [R.C.support 2];decide
  obtain ⟨D⟩:=heldTriple730_exists R.exact (R.C.col 2) (R.C.row 2)
    (R.C.colNZ 2) (R.C.rowNZ 2) idx (by decide) h3
    (by intro j;rw [R.C.support 2];fin_cases j <;> decide)
  have hB3:(activeSlice R.T.rotate.rotate (Matrix.vecMulVec (R.B.col 0) (R.B.row 0))).card=3:=by
    rw [R.B.support 0];decide
  have hb0:0∈activeSlice R.T.rotate.rotate (Matrix.vecMulVec (R.B.col 0) (R.B.row 0)):=by
    rw [R.B.support 0];decide
  obtain ⟨w,hw⟩:=atom_held_right_dyad R.exact.rotate.rotate _ _
    (R.B.colNZ 0) (R.B.rowNZ 0) hB3 0 hb0
  change R.T.U 0=Matrix.vecMulVec w (R.B.row 0) at hw
  have hu0:R.T.U 0=Matrix.vecMulVec (R.C.col 2) (D.b 0):=D.hU 0
  have hwn:w≠0:=by
    intro hz
    have hu:=minimal_U_nonzero (exact_minimal21 R.exact (by simp)) (0:Fin 21)
    exact hu (by rw [hw,hz,Matrix.zero_vecMulVec])
  have he:Matrix.vecMulVec (R.C.col 2) (D.b 0)=(1:K) • Matrix.vecMulVec w (R.B.row 0):=by
    rw [←hu0,hw,one_smul]
  obtain ⟨_,hline⟩:=outer_scaled_lines730 _ _ _ _ (R.C.colNZ 2) hwn
    (D.bNZ 0) (R.B.rowNZ 0) 1 one_ne_zero he
  have hbmem:R.B.row 0∈K∙D.b 0:=by rw [hline];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hbmem
  have hAnn(i:Fin 3) (hi:i≠0):dotProduct (R.B.row 0) (D.d i)=0:=by
    rw [←hc,smul_dotProduct,smul_eq_mul,dotProduct_comm (D.b 0),D.cross i 0 hi,mul_zero]
  let f:Fin 2→Fin 3:=![1,2]
  have hli:LinearIndependent K (![D.d 1,D.d 2]:Fin 2→Fin 3→K):=by
    convert D.dLI.comp f (show Function.Injective f by decide) using 1
    funext j;fin_cases j <;>rfl
  exact ⟨⟨D.d 1,D.d 2,D.hV 1,D.hV 2,D.dNZ 1,D.dNZ 2,hli,hAnn 1 (by decide),hAnn 2 (by decide)⟩⟩

def C2Pair730.swap {R:Raw730 K} (D:C2Pair730 R):C2Pair730 R.swap where
  d11:=D.d12
  d12:=D.d11
  h11:=by rw [Raw730.swap_V11];exact D.h12
  h12:=by rw [Raw730.swap_V12];exact D.h11
  hn11:=D.hn12
  hn12:=D.hn11
  hli:=by
    convert D.hli.comp (![1,0]:Fin 2→Fin 2) (by decide) using 1
    funext j;fin_cases j <;>rfl
  hAnn11:=D.hAnn12
  hAnn12:=D.hAnn11

theorem C2_double_ann_outside730 (R:Raw730 K) (G:RawGeometry730 R)
    (d:Fin 3→K) (hd:d≠0)
    (h0:dotProduct (R.B.row 0) d=0) (h1:dotProduct (R.B.row 1) d=0):
    d∉Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K)):=by
  intro hm
  obtain ⟨x,y,hxy⟩:=Submodule.mem_span_pair.mp hm
  obtain ⟨hb00,hb01,hb10,hb11⟩:=raw730_AB_tree R G
  have e1:=congrArg (dotLin (R.B.row 1)) hxy
  rw [map_add,map_smul,map_smul] at e1
  change x*dotProduct (R.B.row 1) (R.A.col 0)+
    y*dotProduct (R.B.row 1) (R.A.col 1)=dotProduct (R.B.row 1) d at e1
  rw [hb11,h1,mul_zero,add_zero] at e1
  have hx:x=0:=(mul_eq_zero.mp e1).resolve_right hb10
  have e0:=congrArg (dotLin (R.B.row 0)) hxy
  rw [map_add,map_smul,map_smul] at e0
  change x*dotProduct (R.B.row 0) (R.A.col 0)+
    y*dotProduct (R.B.row 0) (R.A.col 1)=dotProduct (R.B.row 0) d at e0
  rw [hx,h0,zero_mul,zero_add] at e0
  have hy:y=0:=(mul_eq_zero.mp e0).resolve_right hb01
  exact hd (by simpa [hx,hy] using hxy.symm)

theorem C2_some_outside730 (R:Raw730 K) (G:RawGeometry730 R) (D:C2Pair730 R):
    D.d11∉Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K))∨
    D.d12∉Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K)):=by
  classical
  by_contra hn
  push_neg at hn
  let H:=Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K))
  let J:=Submodule.span K ({D.d11,D.d12}:Set (Fin 3→K))
  have hJ:Module.finrank K J=2:=by
    change Module.finrank K (Submodule.span K ({D.d11,D.d12}:Set (Fin 3→K)))=2
    rw [←pair_range730,finrank_span_eq_card D.hli,Fintype.card_fin]
  have hH:Module.finrank K H=2:=by
    change Module.finrank K (Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K)))=2
    rw [←pair_range730]
    have he:(![R.A.col 0,R.A.col 1]:Fin 2→Fin 3→K)=R.A.col:=by funext i;fin_cases i <;> rfl
    rw [he,finrank_span_eq_card G.AcolLI,Fintype.card_fin]
  have hle:J≤H:=by
    apply Submodule.span_le.mpr
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hn.1
    · exact hn.2
  have he:J=H:=Submodule.eq_of_le_of_finrank_le hle (by rw [hH,hJ])
  have hker:J≤(dotLin (R.B.row 0)).ker:=by
    apply Submodule.span_le.mpr
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact LinearMap.mem_ker.mpr D.hAnn11
    · exact LinearMap.mem_ker.mpr D.hAnn12
  have hm:R.A.col 0∈J:=by rw [he];exact Submodule.subset_span (by simp)
  exact (raw730_AB_tree R G).1 (LinearMap.mem_ker.mp (hker hm))

structure QDummy730 (R:Raw730 K) where
  pair : C2Pair730 R
  hLI : LinearIndependent K (![R.A.col 0,R.A.col 1,pair.d11]:Fin 3→Fin 3→K)
  guard : dotProduct (R.B.row 1) pair.d11=0∨dotProduct (R.B.row 1) pair.d12≠0

theorem QDummy730_exists (R:Raw730 K):Nonempty (QDummy730 R)∨Nonempty (QDummy730 R.swap):=by
  classical
  have G:=raw730_geometry R
  obtain ⟨D⟩:=C2Pair730_exists R
  have hchoose (D:C2Pair730 R) (hout:D.d11∉Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K)))
      (hguard:dotProduct (R.B.row 1) D.d11=0∨dotProduct (R.B.row 1) D.d12≠0):
      Nonempty (QDummy730 R):=by
    have he:(![R.A.col 0,R.A.col 1]:Fin 2→Fin 3→K)=R.A.col:=by funext i;fin_cases i <;> rfl
    exact ⟨⟨D,extend_two_axes730 _ _ _ (he.symm ▸ G.AcolLI) hout,hguard⟩⟩
  have hswap (hout:D.d12∉Submodule.span K ({R.A.col 0,R.A.col 1}:Set (Fin 3→K)))
      (hguard:dotProduct (R.B.row 1) D.d12=0∨dotProduct (R.B.row 1) D.d11≠0):
      Nonempty (QDummy730 R.swap):=by
    have he:(![R.A.col 0,R.A.col 1]:Fin 2→Fin 3→K)=R.A.col:=by funext i;fin_cases i <;> rfl
    exact ⟨⟨D.swap,extend_two_axes730 _ _ _ (he.symm ▸ G.AcolLI) hout,hguard⟩⟩
  by_cases h11:dotProduct (R.B.row 1) D.d11=0
  · exact Or.inl (hchoose D (C2_double_ann_outside730 R G _ D.hn11 D.hAnn11 h11) (Or.inl h11))
  · by_cases h12:dotProduct (R.B.row 1) D.d12=0
    · exact Or.inr (hswap (C2_double_ann_outside730 R G _ D.hn12 D.hAnn12 h12) (Or.inl h12))
    · rcases C2_some_outside730 R G D with ho|ho
      · exact Or.inl (hchoose D ho (Or.inr h12))
      · exact Or.inr (hswap ho (Or.inr h11))

#print axioms C2Pair730_exists
#print axioms C2_double_ann_outside730
#print axioms C2_some_outside730
#print axioms QDummy730_exists
end M3Low223
