import DyadSelectors

/-! Quotient selector-to-atom theorem for five/six finite dyad groups.
The finite projective intersection cardinal bound and generic physical
classification are inputs; selector construction and native terminal
atomization are explicit. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I J R:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
variable [Fintype J] [Fintype R]

noncomputable def groupLabels (group:I→Option J) (j:J) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>group i=some j)

@[simp] theorem mem_groupLabels (group:I→Option J) (j:J) (i:I) :
    i∈groupLabels group j↔group i=some j := by
  classical
  simp [groupLabels]

/-- Every coordinate dyad word lying in the physical gamma range makes
every linear dyad-selector word a physical gamma word. -/
theorem dyad_coordinate_words_realize
    (T:MatrixTape K P Q S I) (a:I→P→K) (d:I→R→K)
    (hword:∀ p r,(fun i=>a i p*d i r)∈T.gammaLin.range) :
    ∀ φ:Module.Dual K (Matrix P R K),
      (fun i=>φ (Matrix.vecMulVec (a i) (d i)))∈T.gammaLin.range := by
  classical
  intro φ
  have he (i:I) : Matrix.vecMulVec (a i) (d i)=
      ∑ p:P,∑ r:R,(a i p*d i r) • Matrix.single p r (1:K) := by
    ext p r
    simp [Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,
      ite_and,mul_ite,eq_comm,smul_eq_mul]
  have hφ : (fun i=>φ (Matrix.vecMulVec (a i) (d i)))=
      ∑ p:P,∑ r:R,φ (Matrix.single p r (1:K)) • (fun i=>a i p*d i r) := by
    funext i
    rw [he]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
    congr 1
    funext p
    congr 1
    funext r
    ring
  rw [hφ]
  exact Submodule.sum_mem _ (fun p _=>Submodule.sum_mem _ (fun r _=>
    Submodule.smul_mem _ _ (hword p r)))

def groupDyadWord (group:I→Option J) (weight:I→K)
    (w:J→Matrix P R K) (φ:Module.Dual K (Matrix P R K)) : I→K :=
  fun i=> match group i with
    | none => 0
    | some j => weight i*φ (w j)

theorem groupWords_of_coordinates
    (T:MatrixTape K P Q S I) (a:I→P→K) (d:I→R→K)
    (hword:∀ p r,(fun i=>a i p*d i r)∈T.gammaLin.range)
    (group:I→Option J) (weight:I→K) (w:J→Matrix P R K)
    (hgroup:∀ i,Matrix.vecMulVec (a i) (d i)=
      match group i with | none=>0 | some j=>weight i • w j) :
    ∀ φ:Module.Dual K (Matrix P R K),∃ C:Matrix P S K,
      T.gamma C=groupDyadWord group weight w φ := by
  intro φ
  obtain ⟨C,hC⟩:=dyad_coordinate_words_realize T a d hword φ
  refine ⟨C,?_⟩
  funext i
  change T.gammaLin C i=_
  rw [hC,groupDyadWord]
  change φ (Matrix.vecMulVec (a i) (d i))=_
  rw [hgroup]
  cases h:group i <;> simp [map_smul,smul_eq_mul]

def LowGroup (T:MatrixTape K P Q S I) (group:I→Option J) (a:J→P→K) (j:J) : Prop :=
  ∀ i∈groupLabels group j,T.U i∈pointBank (a j)

def HighGroup (T:MatrixTape K P Q S I) (group:I→Option J) (j:J) : Prop :=
  ∃ X:Matrix P Q K, ∃ d:I→K,
    (∀ i∈groupLabels group j,T.U i=d i • X) ∧
      (∀ a:P→K,a≠0→X∉pointBank a)

theorem one_group_selector_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (a:J→P→K) (ha:∀ j,a j≠0)
    (group:I→Option J) (weight:I→K) (w:J→Matrix P R K)
    (hreal:∀ φ:Module.Dual K (Matrix P R K),∃ C:Matrix P S K,
      T.gamma C=groupDyadWord group weight w φ)
    (hactive:∀ j,∃ i,group i=some j ∧ weight i≠0)
    (htype:∀ j,LowGroup T group a j ∨ HighGroup T group j)
    (j:J) (φ:Module.Dual K (Matrix P R K))
    (hφ:φ (w j)≠0) (hzero:∀ k≠j,φ (w k)=0) : ∃ G:Finset I,CAtom T G := by
  classical
  obtain ⟨C,hC⟩:=hreal φ
  let c:=T.gamma C
  have hsup(i:I)(hi:c i≠0):i∈groupLabels group j := by
    have he:=congrFun hC i
    change c i=groupDyadWord group weight w φ i at he
    cases hk:group i with
    | none => exact False.elim (hi (by simpa [groupDyadWord,hk] using he))
    | some k =>
      by_cases hkj:k=j
      · simp [mem_groupLabels,hk,hkj]
      · exact False.elim (hi (by simpa [groupDyadWord,hk,hzero k hkj] using he))
  obtain ⟨i,hi,hwi⟩:=hactive j
  have hci:c i≠0 := by
    change T.gamma C i≠0
    rw [hC]
    simpa [groupDyadWord,hi] using mul_ne_zero hwi hφ
  rcases htype j with hL|⟨X,d,hX,_⟩
  · exact single_low_group_atom hm hq hpoint C c (nativeCB_gamma T hm.1 C)
      (a j) (ha j) _ hL hsup ⟨i,hci⟩
  · exfalso
    apply nativeCB_no_two_proportional_groups hm C c (nativeCB_gamma T hm.1 C) hq X X
    · intro z hz
      exact Or.inl (Submodule.mem_span_singleton.mpr ⟨d z,(hX z (hsup z hz)).symm⟩)
    · exact ⟨i,hci⟩

theorem pair_group_selector_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (a:J→P→K) (ha:∀ j,a j≠0) (hsep:∀ j k,j≠k→a j∉K∙a k)
    (group:I→Option J) (weight:I→K) (w:J→Matrix P R K)
    (hreal:∀ φ:Module.Dual K (Matrix P R K),∃ C:Matrix P S K,
      T.gamma C=groupDyadWord group weight w φ)
    (hactive:∀ j,∃ i,group i=some j ∧ weight i≠0)
    (htype:∀ j,LowGroup T group a j ∨ HighGroup T group j)
    (j k:J) (hjk:j≠k) (φ:Module.Dual K (Matrix P R K))
    (hφj:φ (w j)≠0) (hφk:φ (w k)≠0) (hzero:∀ z≠j,z≠k→φ (w z)=0) :
    ∃ G:Finset I,CAtom T G := by
  classical
  obtain ⟨C,hC⟩:=hreal φ
  let c:=T.gamma C
  let A:=groupLabels group j
  let B:=groupLabels group k
  have hsup(i:I)(hi:c i≠0):i∈A ∨ i∈B := by
    have he:=congrFun hC i
    change c i=groupDyadWord group weight w φ i at he
    cases hz:group i with
    | none => exact False.elim (hi (by simpa [groupDyadWord,hz] using he))
    | some z =>
      by_cases hzj:z=j
      · exact Or.inl ((mem_groupLabels group j i).mpr (hzj ▸ hz))
      · by_cases hzk:z=k
        · exact Or.inr ((mem_groupLabels group k i).mpr (hzk ▸ hz))
        · exact False.elim (hi (by simpa [groupDyadWord,hz,hzero z hzj hzk] using he))
  have hactA:∃ i∈A,c i≠0 := by
    obtain ⟨i,hi,hwi⟩:=hactive j
    refine ⟨i,(mem_groupLabels group j i).mpr hi,?_⟩
    change T.gamma C i≠0
    rw [hC]
    simpa [groupDyadWord,hi] using mul_ne_zero hwi hφj
  have hactB:∃ i∈B,c i≠0 := by
    obtain ⟨i,hi,hwi⟩:=hactive k
    refine ⟨i,(mem_groupLabels group k i).mpr hi,?_⟩
    change T.gamma C i≠0
    rw [hC]
    simpa [groupDyadWord,hi] using mul_ne_zero hwi hφk
  rcases htype j with hL|⟨X,d,hX,hXhigh⟩ <;> rcases htype k with hM|⟨Y,e,hY,hYhigh⟩
  · exact two_low_groups_atom hm hq hpoint C c (nativeCB_gamma T hm.1 C)
      _ _ (ha j) (ha k) (hsep j k hjk) A B hL hM hsup hactA
  · exfalso
    exact mixed_point_proportional_impossible hm C c (nativeCB_gamma T hm.1 C) hq Y (a j)
      (ha j) (hYhigh _ (ha j)) B e hY (fun i hi hc=>hL i ((hsup i hc).resolve_right hi)) hactB
  · exfalso
    exact mixed_point_proportional_impossible hm C c (nativeCB_gamma T hm.1 C) hq X (a k)
      (ha k) (hXhigh _ (ha k)) A d hX (fun i hi hc=>hM i ((hsup i hc).resolve_left hi)) hactA
  · exfalso
    apply nativeCB_no_two_proportional_groups hm C c (nativeCB_gamma T hm.1 C) hq X Y
    · intro i hi
      rcases hsup i hi with h|h
      · exact Or.inl (Submodule.mem_span_singleton.mpr ⟨d i,(hX i h).symm⟩)
      · exact Or.inr (Submodule.mem_span_singleton.mpr ⟨e i,(hY i h).symm⟩)
    · obtain ⟨i,_,hi⟩:=hactA
      exact ⟨i,hi⟩

/-- Complete zero-station finite-dyad selector contradiction, conditional
on the five/six group cardinality, independent-small-subset property,
and the stated physical/coordinate realization hypotheses. -/
theorem finite_dyad_selector_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (a:J→P→K) (d:J→R→K) (ha:∀ j,a j≠0) (hsep:∀ j k,j≠k→a j∉K∙a k)
    (group:I→Option J) (weight:I→K)
    (hreal:∀ φ:Module.Dual K (Matrix P R K),∃ C:Matrix P S K,
      T.gamma C=groupDyadWord group weight (fun j=>Matrix.vecMulVec (a j) (d j)) φ)
    (hactive:∀ j,∃ i,group i=some j ∧ weight i≠0)
    (htype:∀ j,LowGroup T group a j ∨ HighGroup T group j)
    (hJ:Fintype.card J=5 ∨ Fintype.card J=6)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (d j)))=5)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hdRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>d j.val))) :
    ∃ G:Finset I,CAtom T G := by
  classical
  let w:J→Matrix P R K:=fun j=>Matrix.vecMulVec (a j) (d j)
  rcases hJ with h5|h6
  · have hi:LinearIndependent K w := small_dyad_independent a d (by omega) haRank hdRank
    have hn:Nonempty J:=Fintype.card_pos_iff.mp (by omega)
    let j:J:=Classical.choice hn
    obtain ⟨φ,hφ,hzero⟩:=independent_family_selector w hi j
    exact one_group_selector_atom hm hq hpoint a ha group weight w hreal hactive htype j φ hφ hzero
  · haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,k,hjk⟩:=exists_pair_ne J
    obtain ⟨φ,hφj,hφk,hzero⟩:=six_family_pair_selector w h6 hspan
      (fun G hG=>small_subset_dyad_independent a d G hG haRank hdRank) j k hjk
    exact pair_group_selector_atom hm hq hpoint a ha hsep group weight w hreal hactive htype j k hjk φ hφj hφk hzero

#print axioms dyad_coordinate_words_realize
#print axioms groupWords_of_coordinates
#print axioms one_group_selector_atom
#print axioms pair_group_selector_atom
#print axioms finite_dyad_selector_atom
end M3Integration
