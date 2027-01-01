import RegularProjectiveRepresentatives
import RegularMultiGroupMoment
import RegularCrossPlaneTerminal
/-! Projectively paired left and right directions in the rank-three
projected bank.  Many groups specialize to a literal plane; three or
fewer groups isolate by independent dyads and native literal moments. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.literal_direction_to_word
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (kMask k:Fin 3→K) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hm:∀ i∈G,T.maskLin eta kMask i≠0) (i j:G)
    (hp:(T.V i.val).mulVec k∈K∙(T.V j.val).mulVec k) :
    partialWordVector T eta G wf wg i∈K∙partialWordVector T eta G wf wg j := by
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hp
  have hh:=congrArg c.project hs
  rw [map_smul,←c.partial_special_projective_values G hB kMask k wf wg hf hg i,
    ←c.partial_special_projective_values G hB kMask k wf wg hf hg j] at hh
  refine Submodule.mem_span_singleton.mpr ⟨(T.maskLin eta kMask i.val)⁻¹*(s*T.maskLin eta kMask j.val),?_⟩
  rw [mul_smul,←smul_smul,hh,smul_smul,inv_mul_cancel₀ (hm i.val i.property),one_smul]

theorem RegularResponseRows.projectivity_group_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (a kMask k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hCross:FixedCrossRankGeneric T eta a k)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3)
    (hpair:∀ i j:G,(T.W i.val).mulVec a≠0→(T.W j.val).mulVec a≠0→
      partialWordVector T eta G wf wg i≠0→partialWordVector T eta G wf wg j≠0→
      ((T.W i.val).mulVec a∈K∙(T.W j.val).mulVec a ↔
        partialWordVector T eta G wf wg i∈K∙partialWordVector T eta G wf wg j)) : False := by
  classical
  let l:G→Fin 3→K:=fun i=>(T.W i.val).mulVec a
  let b:=partialWordVector T eta G wf wg
  let v:G→Fin 3→K:=fun i=>(T.V i.val).mulVec k
  let R:Type _ := {i:G // l i≠0∧b i≠0}
  obtain ⟨S,hS,hcover⟩:=projective_representatives (fun i:R=>b i.val) (fun i=>i.property.2)
  let J:Type _ := {i:R // i∈S}
  let rep:J→G:=fun j=>j.val.val
  have hlnz (j:J):l (rep j)≠0:=j.val.property.1
  have hbnz (j:J):b (rep j)≠0:=j.val.property.2
  have hbpair (i j:J) (hij:i≠j):b (rep i)∉K∙b (rep j):=
    hS i.val i.property j.val j.property (fun hh=>hij (Subtype.ext hh))
  have hlpair (i j:J) (hij:i≠j):l (rep i)∉K∙l (rep j):=fun hh=>
    hbpair i j hij ((hpair (rep i) (rep j) (hlnz i) (hlnz j) (hbnz i) (hbnz j)).mp hh)
  have hvpair (i j:J) (hij:i≠j):v (rep i)∉K∙v (rep j):=fun hh=>
    hbpair i j hij (c.literal_direction_to_word G hB kMask k wf wg hf hg hm (rep i) (rep j) hh)
  have hproj (i:G):c.project (v i)=T.maskLin eta kMask i.val•b i:=(c.partial_special_projective_values G hB kMask k wf wg hf hg i).symm
  have hvnz (j:J):v (rep j)≠0:=by
    intro hz
    have hh:=hproj (rep j)
    rw [hz,map_zero] at hh
    exact (hbnz j) ((smul_eq_zero.mp hh.symm).resolve_left (hm _ (rep j).property))
  have hcover' (i:G) (hi:l i≠0) (hb:b i≠0):∃ j:J,b i∈K∙b (rep j):=by
    obtain ⟨j,hj,hp⟩:=hcover ⟨i,hi,hb⟩
    exact ⟨⟨j,hj⟩,hp⟩
  by_cases hJ:4≤Fintype.card J
  · exact c.fixed_rank_three_many_groups_impossible heta G hB a kMask k ha hk wf wg hf hg hV hgen hm hCross hL
      rep hJ hlnz hvnz hlpair hvpair hcover'
  have hJ3:Fintype.card J≤3:=by omega
  let co:J→I→K:=fun j=>responderWeight T k G (rep j).val
  have hsupp (j:J) (i:I) (hi:i∉G):co j i=0:=responderWeight_zero_outside T k G (rep j).val i hi
  have hnline (i:G) (j:J) (hi:co j i.val≠0):v i∈K∙v (rep j):=by
    by_contra he
    exact hi (responderWeight_zero_nonprop T k G (rep j).val i.val he)
  have hB0 (i:G) (hi:b i=0):v i=0:=by
    apply c.generic_project_zero_literal heta a k hgen i.val
    rw [hproj,hi,smul_zero]
  have hCo0 (i:G) (j:J) (hi:v i=0):co j i.val=0:=by
    have he:v i∈K∙v (rep j):=by rw [hi];exact Submodule.zero_mem _
    exact (smul_eq_zero.mp ((responderWeight_smul T k G (rep j).val i.val i.property he).trans hi)).resolve_right (hvnz j)
  have hleft (j:J) (i:G) (hi:co j i.val≠0):l i∈K∙l (rep j):=by
    by_cases hz:l i=0
    · rw [hz];exact Submodule.zero_mem _
    have hb:b i≠0:=fun he=>hi (hCo0 i j (hB0 i he))
    exact (hpair i (rep j) hz (hlnz j) hb (hbnz j)).mpr
      (c.literal_direction_to_word G hB kMask k wf wg hf hg hm i (rep j) (hnline i j hi))
  have hgroup (i:G) (hi:l i≠0):v i=∑ j,co j i.val•v (rep j):=by
    by_cases hb:b i=0
    · rw [hB0 i hb]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [hCo0 i j (hB0 i hb),zero_smul]
    obtain ⟨j,hj⟩:=hcover' i hi hb
    have hLit:v i∈K∙v (rep j):=c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen i (rep j) hj
    have hscalar:=responderWeight_smul T k G (rep j).val i.val i.property hLit
    rw [Finset.sum_eq_single j]
    · exact hscalar.symm
    · intro j' hj' hne
      by_cases hz:co j' i.val=0
      · rw [hz,zero_smul]
      have hp:=hnline i j' hz
      obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hLit
      have hs0:s≠0:=by
        intro he
        rw [he,zero_smul] at hs
        exact hb ((smul_eq_zero.mp (by rw [←hproj,←hs,map_zero]:T.maskLin eta kMask i.val•b i=0)).resolve_left (hm _ i.property))
      have hbad:v (rep j)∈K∙v (rep j'):=by
        have hh: s⁻¹•v i∈K∙v (rep j'):=(K∙v (rep j')).smul_mem _ hp
        rwa [←hs,smul_smul,inv_mul_cancel₀ hs0,one_smul] at hh
      exact False.elim (hvpair j j' hne.symm hbad)
    · simp
  have hgroupAll (i:I) (hi:(T.W i).mulVec a≠0):(T.V i).mulVec k=∑ j,co j i•v (rep j):=by
    by_cases hI:i∈G
    · exact hgroup ⟨i,hI⟩ hi
    · rw [hV i hI];symm;apply Finset.sum_eq_zero;intro j hj;rw [hsupp j i hI,zero_smul]
  let b':J→Fin 2→K:=fun j=>c.project (v (rep j))
  have hb'nz (j:J):b' j≠0:=by rw [show b' j=c.project (v (rep j)) from rfl,hproj];exact smul_ne_zero (hm _ (rep j).property) (hbnz j)
  have hb'pair (i j:J) (hij:i≠j):b' i∉K∙b' j:=by
    intro hh
    apply hvpair i j hij
    exact c.projective_lift_of_avoidance heta _ _ (hgen.1 (rep i).val (rep j).val) hh
  have hLI:=pairwise_nonprop_three_dyads (l∘rep) b' hJ3 hlnz hb'nz hlpair hb'pair
  have hprojGroup (i:G) (hi:l i≠0):T.maskLin eta kMask i.val•b i=∑ j,co j i.val•b' j:=by
    rw [←hproj,hgroup i hi,map_sum]
    simp [b']
  exact literal_multi_group_moment_impossible h eta a k ha hk (v∘rep) co hgroupAll (fun j=>hgen.2 G (rep j).val)
    (independent_dyad_group_moments h eta kMask a G hB hzero wf wg (l∘rep) b' co hlnz hLI hsupp hleft hprojGroup)

#print axioms RegularResponseRows.literal_direction_to_word
#print axioms RegularResponseRows.projectivity_group_impossible
end M3Atoms
