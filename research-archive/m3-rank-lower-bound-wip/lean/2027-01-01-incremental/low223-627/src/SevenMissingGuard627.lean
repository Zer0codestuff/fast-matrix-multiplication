import SevenExtraClass627
/-! A mixed-covered plane cannot include any label of its missing
A′ atom, independent of chart parameters. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem colDir_of_outer627 (a r t:Vec3 K) (hr:r≠0)
    (h:Matrix.vecMulVec a r∈pointBank t):a∈K∙t:=by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
  apply (Submodule.smul_mem_iff _ hj).mp
  convert h j using 1
  funext k
  simp [Matrix.vecMulVec_apply,mul_comm]

theorem rowDir_of_outer627 (a r p:Vec3 K) (ha:a≠0)
    (h:Matrix.vecMulVec a r∈rowOnlyBank (K∙p)):r∈K∙p:=by
  apply colDir_of_outer627 r a p ha
  change Matrix.vecMulVec r a∈pointBank p
  rw [←Matrix.transpose_vecMulVec]
  exact h


namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem covered_Wmixed_literal (h:S.BrentExact) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice S.rotate (Matrix.vecMulVec a r)).card=3)
    (hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec a r)):
    ∃c:K,c≠0∧S.W Q.M.l=Matrix.vecMulVec P.t (c•r):=by
  have hW1:S.W Q.M.l∈pointBank P.t:=by
    have hh:=rankOne_support3_bank h.rotate.rotate P.t P.b P.ht P.hb (by simp)
      (by rw [P.hmiss];exact P.hmiss3)
    rw [←hh];exact activeU_mem S.rotate.rotate _ _ (P.hmiss.symm▸Q.M.hl)
  have hW2:S.W Q.M.l∈rowOnlyBank (K∙r):=
    rankOne_support3_transpose_bank h.rotate a r ha hr (by simp) h3 _ hl
  have hW:S.W Q.M.l∈pointBank P.t⊓rowOnlyBank (K∙r):=⟨hW1,hW2⟩
  rw [point_row_intersection730 P.t r P.ht hr] at hW
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hW
  have hcn:c≠0:=by
    intro hz;apply minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) Q.M.l
    change S.W Q.M.l=0
    simpa [hz] using hc.symm
  refine ⟨c,hcn,?_⟩
  rw [←hc]
  ext i j;simp [Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem covered_missing_pure (h:S.BrentExact) (i:Fin 21) (hiI:i∈P.I) (hiC:i∈P.C2):
    S.W i∈pointBank Q.M.t:=by
  by_contra hn
  have hiL:i∉P.Lmiss:=fun hl=>Finset.disjoint_left.mp P.hC2miss hiC hl
  have hL:=Q.nonpure_extra_mixed_row h P.a2 P.r2 P.ha2 P.hr2
    (by rw [P.hC2];exact P.hC23) i (Finset.mem_sdiff.mpr ⟨hiI,hiL⟩)
    (P.hC2.symm▸hiC) hn
  rw [P.hC2] at hL
  exact Finset.disjoint_left.mp P.hC2miss hL Q.M.hl

theorem covered_missing_excluded (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (i:Fin 21) (hiI:i∈P.I) (hiC:i∈P.C2):False:=by
  classical
  have hiL:i∉P.Lmiss:=fun hl=>Finset.disjoint_left.mp P.hC2miss hiC hl
  have hiO:i∉D.O:=by
    rw [E.hO]
    intro hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact Finset.disjoint_left.mp P.h02 hiC E.heC0
    · have he:i=E.f:=Finset.mem_singleton.mp hm
      exact Finset.disjoint_left.mp P.hC12 E.hfC1 (he▸hiC)
  have hic:i∈Q.cut:=Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiI,hiL⟩,hiO⟩
  have hpure:=Q.covered_missing_pure h i hiI hiC
  have hpost:∃r:Vec3 K,r∉K∙Q.p∧S.W Q.M.l=Matrix.vecMulVec P.t r:=by
    rcases hcov with h1|h2
    · have hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec P.a0 P.r0):=by rw [P.hC0,h1];exact E.hl1C0
      obtain ⟨c,hcn,hW⟩:=Q.covered_Wmixed_literal h P.a0 P.r0 P.ha0 P.hr0 (by rw [P.hC0];exact P.hC03) hl
      exact ⟨c•P.r0,fun hm=>(Q.covered_row_distinct h (Or.inl h1) P.a0 P.r0 P.ha0 P.hr0 (by rw [P.hC0];exact P.hC03) hl) ((Submodule.smul_mem_iff _ hcn).mp hm),hW⟩
    · have hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec P.a1 P.r1):=by rw [P.hC1,h2];exact E.hl2C1
      obtain ⟨c,hcn,hW⟩:=Q.covered_Wmixed_literal h P.a1 P.r1 P.ha1 P.hr1 (by rw [P.hC1];exact P.hC13) hl
      exact ⟨c•P.r1,fun hm=>(Q.covered_row_distinct h (Or.inr h2) P.a1 P.r1 P.ha1 P.hr1 (by rw [P.hC1];exact P.hC13) hl) ((Submodule.smul_mem_iff _ hcn).mp hm),hW⟩
  obtain ⟨r,hr,hW⟩:=hpost
  have hpRow:S.W i∈rowOnlyBank (K∙Q.p):=Q.covered_cut_pure_row h hcov r hr hW i hic hpure
  obtain ⟨v,hv⟩:=rowBank_outer627 Q.p Q.hp (S.W i) hpRow
  have hv0:v≠0:=by
    intro hz;apply minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) i
    change S.W i=0
    rw [hv,hz,Matrix.zero_vecMulVec]
  have hrow:S.W i∈rowOnlyBank (K∙P.r2):=
    rankOne_support3_transpose_bank h.rotate P.a2 P.r2 P.ha2 P.hr2 (by simp)
      (by rw [P.hC2];exact P.hC23) i (P.hC2.symm▸hiC)
  rw [hv] at hrow
  have hpline:=rowDir_of_outer627 v Q.p P.r2 hv0 hrow
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hpline
  apply Q.selector_pairing_nonzero h
  rw [←hd,smul_dotProduct,P.hC2orth,smul_zero]

end SevenBase627
#print axioms colDir_of_outer627
#print axioms rowDir_of_outer627
#print axioms SevenBase627.covered_missing_excluded
end M3Low627
