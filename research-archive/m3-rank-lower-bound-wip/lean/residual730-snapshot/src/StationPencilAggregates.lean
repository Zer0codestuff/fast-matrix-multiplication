import CommonRowSeven
/-! An actual station in a supported binary pencil of at most seven labels
forces both physical aggregates to have dimension two. Common row and
common column are excluded symmetrically by the fullpoint4 theorem. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem old_colAggregate_line730 (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (hC:Matrix.vecMulVec a r∈E)
    (hOne:Module.finrank K (colAggregate E)≤1) :
    E≤pointBank a:=by
  obtain ⟨s,hs⟩:=M3Pointcap.exists_nonzero_coord hr
  have hmem:a∈colAggregate E:=by
    apply (Submodule.smul_mem_iff _ hs).mp
    have hh:(fun p=>Matrix.vecMulVec a r p s)∈colAggregate E:=
      Submodule.subset_span ⟨_,hC,s,rfl⟩
    convert hh using 1
    funext p
    simp [Matrix.vecMulVec_apply,mul_comm]
  have hle:K∙a≤colAggregate E:=(Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  have he:K∙a=colAggregate E:=Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_singleton ha]; exact hOne)
  intro C hC' q
  rw [he]
  exact Submodule.subset_span ⟨C,hC',q,rfl⟩

theorem station_pencil_aggregate_two730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hG:G.card≤7)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h2:Module.finrank K E=2)
    (a0 r0:Fin 3→K) (ha0:a0≠0) (hr0:r0≠0)
    (hC0:Matrix.vecMulVec a0 r0∈E)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3):
    2≤Module.finrank K (colAggregate E) ∧ 2≤Module.finrank K (rowAggregate E):=by
  classical
  let C0:=Matrix.vecMulVec a0 r0
  let G0:=activeSlice T C0
  have hC0nz:C0≠0:=by
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha0
    obtain ⟨s,hs⟩:=M3Pointcap.exists_nonzero_coord hr0
    intro hz
    have he:=congrFun (congrFun hz p) s
    exact mul_ne_zero hp hs (by simpa [C0,Matrix.vecMulVec_apply] using he)
  obtain ⟨C1,hC1,hout⟩:∃ C∈E,C∉K∙C0:=by
    by_contra hn
    have hle:E≤K∙C0:=by intro C hC; by_contra hbad; exact hn ⟨C,hC,hbad⟩
    have hh:=Submodule.finrank_mono hle
    rw [h2,finrank_span_singleton hC0nz] at hh
    omega
  have hG0:G0⊆G:=by
    intro i hi
    by_contra hn
    exact (show T.gamma C0 i≠0 by simpa [G0,activeSlice] using hi) (hE C0 hC0 i hn)
  have hG1:(activeSlice T C1)⊆G:=by
    intro i hi
    by_contra hn
    exact (show T.gamma C1 i≠0 by simpa [activeSlice] using hi) (hE C1 hC1 i hn)
  have ho:((activeSlice T C1)\G0).card≤4:=by
    have hh:=Finset.card_le_card (show (activeSlice T C1)\G0⊆G\G0 from
      by intro i hi;exact Finset.mem_sdiff.mpr ⟨hG1 (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩)
    rw [Finset.card_sdiff_of_subset hG0] at hh
    have hg0:G0.card=3:=h3
    omega
  have hnoCol:¬ E≤pointBank (Q:=Fin 3) a0:=by
    intro hh
    obtain ⟨r1,h1⟩:=pointBank_outer_exists a0 C1 (hh hC1)
    have hr1:r1≠0:=by
      intro hz
      apply hout
      rw [h1,hz,Matrix.vecMulVec_zero]
      exact Submodule.zero_mem _
    have hd:K∙r1≠K∙r0:=by
      intro he
      apply hout
      have hh:r1∈K∙r0:=by rw [←he]; exact Submodule.mem_span_singleton_self _
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
      refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
      rw [h1,←hc]
      ext i j
      simp [C0,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_comm,mul_left_comm]
    have h0r:activeSlice T.reverse.rotate (Matrix.vecMulVec r0 a0)=G0:=
      activeSlice_reverse_rotate_outer T a0 r0
    have h1r:activeSlice T.reverse.rotate (Matrix.vecMulVec r1 a0)=activeSlice T C1:=by
      rw [activeSlice_reverse_rotate_outer,←h1]
    exact common_row_two_tests_impossible730 h.reverse.rotate hI r0 r1 a0 hr0 hr1 ha0 hd
      (by rw [h0r]; exact h3) (by rwa [h1r,h0r])
  have hnoRow:¬ ∀ C∈E,C.transpose∈pointBank (Q:=Fin 3) r0:=by
    intro hh
    obtain ⟨a1,h1⟩:=pointBank_outer_exists r0 C1.transpose (hh C1 hC1)
    have he:C1=Matrix.vecMulVec a1 r0:=by
      have hte:=congrArg Matrix.transpose h1
      simpa [Matrix.transpose_vecMulVec] using hte
    have ha1:a1≠0:=by
      intro hz
      apply hout
      rw [he,hz,Matrix.zero_vecMulVec]
      exact Submodule.zero_mem _
    have hd:K∙a1≠K∙a0:=by
      intro hz
      apply hout
      have hh:a1∈K∙a0:=by rw [←hz]; exact Submodule.mem_span_singleton_self _
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
      refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
      rw [he,←hc]
      ext i j
      simp [C0,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    exact common_row_two_tests_impossible730 h hI a0 a1 r0 ha0 ha1 hr0 hd h3 (by rwa [←he])
  constructor
  · by_contra! hsmall
    exact hnoCol (old_colAggregate_line730 E a0 r0 ha0 hr0 hC0 (by omega))
  · by_contra! hsmall
    apply hnoRow
    let tr:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K:=
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    have hmem:Matrix.vecMulVec r0 a0∈E.map tr:=by
      refine ⟨C0,hC0,?_⟩
      change C0.transpose=_
      simp [C0,Matrix.transpose_vecMulVec]
    have hh:Module.finrank K (colAggregate (E.map tr))≤1:=by
      change Module.finrank K (rowAggregate E)≤1
      omega
    have hle:=old_colAggregate_line730 (E.map tr) r0 a0 hr0 ha0 hmem hh
    intro C hC
    exact hle ⟨C,hC,rfl⟩

#print axioms old_colAggregate_line730
#print axioms station_pencil_aggregate_two730
end M3Low223
