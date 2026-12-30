import TwinPlaneSplit

/-! Canonical source body: HighSplitProbe -/

/-! Isolating a physical split group by its two distinct projected
W row lines. All probes are derived, not additional hypotheses. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

variable {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} {a r:Fin 3→K} {I₀:Finset I}

theorem group_probe (C:TwinPlaneSplit T a r I₀) (g h:Fin 2) (hne:g≠h):
    ∃u:Fin 3→K,dotProduct (C.normal g) u=1∧dotProduct (C.normal h) u=0:=by
  have hli:LinearIndependent K (![C.normal g,C.normal h]:Fin 2→Fin 3→K):=by
    apply linearIndependent_fin2.mpr
    exact ⟨C.normalNonzero h,fun c hc=>C.normalDistinct g h hne (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
  obtain ⟨u,v,hu₁,hu₀,hv₀,hv₁⟩:=dual_pair (C.normal g) (C.normal h) hli
  exact ⟨u,by rw [dotProduct_comm];exact hu₁,by rw [dotProduct_comm];exact hu₀⟩

theorem gamma_probe_nonzero (C:TwinPlaneSplit T a r I₀) (g:Fin 2) (u:Fin 3→K)
    (hu:dotProduct (C.normal g) u=1) (i:I) (hi:i∈C.group g):
    T.gamma (Matrix.vecMulVec u r) i≠0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (C.rowLine g i hi)
  have hc0:c≠0:=by intro hz;apply C.rowNonzero g i hi;rw [←hc,hz,zero_smul]
  rw [gamma_outer_wRow,←hc,smul_dotProduct,hu,smul_eq_mul,mul_one]
  exact hc0

theorem gamma_probe_zero (C:TwinPlaneSplit T a r I₀) (g:Fin 2) (u:Fin 3→K)
    (hu:dotProduct (C.normal g) u=0) (i:I) (hi:i∈C.group g):
    T.gamma (Matrix.vecMulVec u r) i=0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (C.rowLine g i hi)
  rw [gamma_outer_wRow,←hc,smul_dotProduct,hu,smul_zero]

theorem group_other_mem (C:TwinPlaneSplit T a r I₀) (g h:Fin 2) (hne:g≠h)
    (i:I) (hi:i∉I₀) (hL:i∉activeSlice T (Matrix.vecMulVec a r)) (hg:i∉C.group g):
    i∈C.group h:=by
  have hh: i∈C.group 0∪C.group 1:=(C.exterior i).mpr ⟨hi,hL⟩
  have hd:=Finset.mem_union.mp hh
  fin_cases g <;>fin_cases h
  · exact False.elim (hne rfl)
  · exact hd.resolve_left hg
  · exact hd.resolve_right hg
  · exact False.elim (hne rfl)

theorem beta_old_zero (hT:T.BrentExact) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (B:(leftApply (Q:=Fin 3) r).ker) (i:I) (hi:i∈activeSlice T (Matrix.vecMulVec a r)):
    T.beta B.val i=0:=by
  have hV:=rankOne_support3_transpose_bank hT a r ha hr (by simp) h3 i hi
  have hB:traceLinearMap B.val∈(rowOnlyBank (P:=Fin 3) (K∙r)).dualAnnihilator:=
    (leftApply_zero_iff_ann_rowBank r B.val).mp B.property
  exact (Submodule.mem_dualAnnihilator _).mp hB _ hV

#print axioms group_probe
#print axioms gamma_probe_nonzero
#print axioms gamma_probe_zero
#print axioms group_other_mem
#print axioms beta_old_zero
end M3High222
