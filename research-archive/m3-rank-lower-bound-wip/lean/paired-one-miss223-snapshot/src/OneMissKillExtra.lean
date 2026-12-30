import OneMissProbe

/-! Exact scalar isolation of a reciprocal A-tail from the selector.
The old missed B bank and shared X disappear under the chosen physical
tests; the other A station and same-station other labels disappear by
their reciprocal rows. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I
local notation "M" => Matrix (Fin 3) (Fin 3) K

theorem rowBank_ann_gamma (T:Tape) (s a p:Fin 3→K) (i:I)
    (hW:(T.W i).transpose∈pointBank p) (hpa:dotProduct p a=0) :
    T.gamma (Matrix.vecMulVec a s) i=0 := by
  rw [gamma_outer_wRow]
  have he: wRow T s i∈K∙p:=point_row_vecMul_mem p s (T.W i) hW
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp he
  rw [←hd,smul_dotProduct,hpa,smul_zero]

set_option maxHeartbeats 800000 in
theorem kill_extra_in_A
    {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (q p t:Fin 3→K) (hq:q≠0) (ht:t≠0)
    (G O:Finset I) (hG3:G.card=3) (hG:∀i∈G,T.W i∈pointBank t)
    (hdis:Disjoint G O)
    (X:I) (hVX:T.V X∈pointBank q)
    (hα:∀i∉insert X (G∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (q0 p0 q1 p1:Fin 3→K) (hq0:q0≠0) (hp0:p0≠0) (hq1:q1≠0) (hp1:p1≠0)
    (hA0:(activeSlice T.rotate (Matrix.vecMulVec q0 p0)).card=3)
    (hA1:(activeSlice T.rotate (Matrix.vecMulVec q1 p1)).card=3)
    (hRows:LinearIndependent K (![p0,p1]:Fin 2→Fin 3→K))
    (hX0:X∉activeSlice T.rotate (Matrix.vecMulVec q0 p0))
    (hO:∀i∈O,i∈activeSlice T.rotate (Matrix.vecMulVec q0 p0)∨
      i∈activeSlice T.rotate (Matrix.vecMulVec q1 p1))
    (e:I) (he:e∈O) (heA:e∈activeSlice T.rotate (Matrix.vecMulVec q0 p0)) :
    T.alpha (Matrix.vecMulVec q p) e=0 := by
  classical
  let L:=activeSlice T.rotate (Matrix.vecMulVec q0 p0)
  have heG:e∉G:=fun hm=>Finset.disjoint_left.mp hdis hm he
  have heX:e≠X:=fun he=>hX0 (he ▸ heA)
  have hqnot:q∉K∙q0:=outside_filled_point_not_line h.rotate hI q q0 hq0 L hA0
    (fun i hi=>rankOne_support3_bank h.rotate q0 p0 hq0 hp0 (by simp) hA0 ▸ activeU_mem T.rotate L i hi)
    X hX0 hVX
  have hqPair:=independent_of_distinct_lines hq hq0 (span_line_ne_of_not_mem q q0 hqnot)
  obtain ⟨_,ell,_,_,hell0,hell1⟩:=dual_pair q q0 hqPair
  obtain ⟨a,_,ha0,ha1,_,_⟩:=dual_pair p0 p1 hRows
  rw [dotProduct_comm] at ha0 ha1
  obtain ⟨b,d,hfac,hrec⟩:=rankOne_support3_reciprocal h.rotate q0 p0 hq0 hp0 (by simp) hA0
  let je:{i // i∈L}:=⟨e,heA⟩
  let z:=d je
  have hz0:z≠0:=by
    intro hz
    have hh:=hrec je je
    change T.alpha (Matrix.vecMulVec q0 p0) e*dotProduct z (b je)=_ at hh
    rw [hz,zero_dotProduct,mul_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  have hWe:T.W e=Matrix.vecMulVec z p0:=(hfac je).2
  have hznot:z∉K∙t:=outside_filled_point_not_line h.rotate.rotate hI z t ht G hG3 hG e heG
    (by change T.W e∈pointBank z;rw [hWe];exact outer_in_pointBank z p0)
  have htPair:=independent_of_distinct_lines hz0 ht (span_line_ne_of_not_mem z t hznot)
  obtain ⟨s,_,hsz,hst,_,_⟩:=dual_pair z t htPair
  let A:=Matrix.vecMulVec q p
  let C:=Matrix.vecMulVec a s
  let F:=fun i:I=>T.gamma C i*T.alpha A i*dotProduct ell ((T.V i).mulVec z)
  have hsum:∑ i,F i=0:=native_selector_scalar_zero h q p a s ell z hell0
  have hkill (i:I) (hi:i≠e):F i=0:=by
    by_cases hix:i=X
    · subst i
      have hh:=point_scalar_zero q ell z (T.V X) hVX hell0
      simp [F,hh]
    by_cases hiG:i∈G
    · have hh:T.gamma C i=0:=by
        change T.gamma (Matrix.vecMulVec a s) i=0
        rw [gamma_outer_wRow,show wRow T s i=0 from point_column_vecMul_zero t s (T.W i) (hG i hiG) hst,zero_dotProduct]
      simp [F,hh]
    by_cases hiO:i∈O
    · rcases hO i hiO with hcur|hother
      · let ji:{j // j∈L}:=⟨i,hcur⟩
        have hne:je≠ji:=fun h=>hi ((congrArg Subtype.val h).symm)
        have hrec':T.alpha (Matrix.vecMulVec q0 p0) e*dotProduct z (b ji)=0:=by
          have hh:=hrec je ji
          rwa [if_neg hne] at hh
        have hαe:T.alpha (Matrix.vecMulVec q0 p0) e≠0:=(Finset.mem_filter.mp heA).2
        have hb0:dotProduct (b ji) z=0:=by
          rw [dotProduct_comm]
          exact (mul_eq_zero.mp hrec').resolve_left hαe
        have hVi:T.V i=Matrix.vecMulVec q0 (b ji):=(hfac ji).1
        have hh:dotProduct ell ((T.V i).mulVec z)=0:=by
          rw [hVi,eval_outer_scalar,hb0,zero_mul]
        simp [F,hh]
      · have hWi:(T.W i).transpose∈pointBank p1:=
          rankOne_support3_transpose_bank h.rotate q1 p1 hq1 hp1 (by simp) hA1 i hother
        have hh:T.gamma C i=0:=rowBank_ann_gamma T s a p1 i hWi ha1
        simp [F,hh]
    · have hh:T.alpha A i=0:=hα i (by simp [hix,hiG,hiO])
      simp [F,hh]
  have hsingle: (∑ i,F i)=F e:=by
    apply Finset.sum_eq_single e
    · intro i hi hine
      exact hkill i hine
    · simp
  rw [hsingle] at hsum
  have hγ:T.gamma C e=1:=by
    change T.gamma (Matrix.vecMulVec a s) e=1
    rw [gamma_outer_wRow,wRow_outer T s e z p0 hWe,hsz,one_smul,ha0]
  have hrec':T.alpha (Matrix.vecMulVec q0 p0) e*dotProduct z (b je)=1:=by
    have hh:=hrec je je
    rwa [if_pos rfl] at hh
  have hbne:dotProduct (b je) z≠0:=by
    intro hz
    rw [dotProduct_comm] at hz
    rw [hz,mul_zero] at hrec'
    exact zero_ne_one hrec'
  have hVe:T.V e=Matrix.vecMulVec q0 (b je):=(hfac je).1
  have hEval:dotProduct ell ((T.V e).mulVec z)≠0:=by
    rw [hVe,eval_outer_scalar,hell1,mul_one]
    exact hbne
  change T.gamma C e*T.alpha A e*dotProduct ell ((T.V e).mulVec z)=0 at hsum
  rw [hγ,one_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hEval

#print axioms rowBank_ann_gamma
#print axioms kill_extra_in_A
end M3OneMiss
