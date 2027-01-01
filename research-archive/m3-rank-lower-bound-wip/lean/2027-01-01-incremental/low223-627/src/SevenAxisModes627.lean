import SevenMissingGuard627
/-! Classify the exact-seven mixed overlap via the two native known
extra columns. Both are nonzero, including when a chart parameter vanishes. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem same_line_of_nonzero_mem627 (a b:Vec3 K) (ha:a≠0) (hb:b≠0) (h:a∈K∙b):
    K∙a=K∙b:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hc0:c≠0:=by intro hz;apply ha;simpa [hz] using hc.symm
  rw [←hc,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0)]

theorem outer_in_pointBank_iff627 (a r t:Vec3 K) (hr:r≠0):
    Matrix.vecMulVec a r∈pointBank t↔a∈K∙t:=by
  exact ⟨fun h=>colDir_of_outer627 a r t hr h,fun h j=>by
    convert Submodule.smul_mem (K∙t) (r j) h using 1
    funext k;simp [Matrix.vecMulVec_apply,mul_comm]⟩

theorem pointBank_line_eq627 (a b:Vec3 K) (h:K∙a=K∙b):
    pointBank (Q:=Fin 3) a=pointBank b:=by
  ext M;constructor <;> intro hm j
  · rw [←h];exact hm j
  · rw [h];exact hm j

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem pure_e_iff_line (h:S.BrentExact)
    (r:Vec3 K) (hr:r≠0) (he:S.W E.e=Matrix.vecMulVec vec2 r):
    Q.M.l≠E.l1↔K∙Q.M.t=K∙(vec2:Vec3 K):=by
  constructor
  · intro hn
    have he':S.W E.e∈pointBank Q.M.t:=by
      by_contra hn'
      exact hn ((Q.extra_e_nonpure_iff h).mp hn')
    rw [he,outer_in_pointBank_iff627 _ _ _ hr] at he'
    exact (same_line_of_nonzero_mem627 vec2 Q.M.t frame_vec2_ne730 Q.M.ht he').symm
  · intro ht hl
    have hne: S.W E.e∉pointBank Q.M.t:=(Q.extra_e_nonpure_iff h).mpr hl
    apply hne
    rw [he,pointBank_line_eq627 _ _ ht]
    exact pointBank_outer730 _ _

theorem pure_f_iff_line (h:S.BrentExact)
    (v r:Vec3 K) (hv:v≠0) (hr:r≠0) (hf:S.W E.f=Matrix.vecMulVec v r):
    Q.M.l≠E.l2↔K∙Q.M.t=K∙v:=by
  constructor
  · intro hn
    have hf':S.W E.f∈pointBank Q.M.t:=by
      by_contra hn'
      exact hn ((Q.extra_f_nonpure_iff h).mp hn')
    rw [hf,outer_in_pointBank_iff627 _ _ _ hr] at hf'
    exact (same_line_of_nonzero_mem627 v Q.M.t hv Q.M.ht hf').symm
  · intro ht hl
    have hne: S.W E.f∉pointBank Q.M.t:=(Q.extra_f_nonpure_iff h).mpr hl
    apply hne
    rw [hf,pointBank_line_eq627 _ _ ht]
    exact pointBank_outer730 _ _

theorem mixed_is_covered_iff_axes (h:S.BrentExact)
    (v r s:Vec3 K) (hv:v≠0) (hr:r≠0) (hs:s≠0)
    (he:S.W E.e=Matrix.vecMulVec vec2 r) (hf:S.W E.f=Matrix.vecMulVec v s):
    (Q.M.l=E.l1∨Q.M.l=E.l2)↔K∙v≠K∙(vec2:Vec3 K):=by
  have hE:=Q.pure_e_iff_line h r hr he
  have hF:=Q.pure_f_iff_line h v s hv hs hf
  constructor
  · intro hl hline
    rw [hline] at hF
    rcases hl with h1|h2
    · have hnot:Q.M.l≠E.l2:=fun he=>E.hlne (h1.symm.trans he)
      exact (hE.mpr (hF.mp hnot)) h1
    · have hnot:Q.M.l≠E.l1:=fun he=>E.hlne (he.symm.trans h2)
      exact (hF.mpr (hE.mp hnot)) h2
  · intro hn
    by_contra hno
    push_neg at hno
    exact hn ((hF.mp hno.2).symm.trans (hE.mp hno.1))

theorem bare_mixed_forces_axis (h:S.BrentExact)
    (r:Vec3 K) (hr:r≠0) (he:S.W E.e=Matrix.vecMulVec vec2 r)
    (hbare:Q.M.l≠E.l1∧Q.M.l≠E.l2):
    K∙Q.M.t=K∙(vec2:Vec3 K):=(Q.pure_e_iff_line h r hr he).mp hbare.1

theorem mixed_col_third_ne (h:S.BrentExact)
    (v r s:Vec3 K) (hv:v 2≠0) (hr:r≠0) (hs:s≠0)
    (he:S.W E.e=Matrix.vecMulVec vec2 r) (hf:S.W E.f=Matrix.vecMulVec v s):
    Q.M.t 2≠0:=by
  by_cases h1:Q.M.l=E.l1
  · have hline:K∙Q.M.t=K∙v:=(Q.pure_f_iff_line h v s (fun h=>hv (congrFun h 2)) hs hf).mp
      (fun hh=>E.hlne (h1.symm.trans hh))
    have ht:Q.M.t∈K∙v:=by rw [←hline];exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ht
    have hc0:c≠0:=by intro hz;apply Q.M.ht;simpa [hz] using hc.symm
    rw [←hc,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc0 hv
  · have hline:K∙Q.M.t=K∙(vec2:Vec3 K):=(Q.pure_e_iff_line h r hr he).mp h1
    have ht:Q.M.t∈K∙(vec2:Vec3 K):=by rw [←hline];exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ht
    have hc0:c≠0:=by intro hz;apply Q.M.ht;simpa [hz] using hc.symm
    simpa [←hc,vec2] using hc0

end SevenBase627
#print axioms same_line_of_nonzero_mem627
#print axioms outer_in_pointBank_iff627
#print axioms SevenBase627.pure_e_iff_line
#print axioms SevenBase627.pure_f_iff_line
#print axioms SevenBase627.mixed_is_covered_iff_axes
#print axioms SevenBase627.mixed_col_third_ne
end M3Low627
