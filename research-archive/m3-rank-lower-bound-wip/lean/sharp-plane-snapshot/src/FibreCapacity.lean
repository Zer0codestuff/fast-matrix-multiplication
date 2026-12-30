import LocalSaturation

/-! Every exterior ratio fibre of a hypothetical nine-plane has at most
five labels: six labels force a six-term saturated native rowbank,
contradicting the already verified weak point capacity four. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

noncomputable def fibreLabels (G:Finset I) (t:Outside G→K) (l:K) : Finset I := by
  classical
  exact (Finset.univ.filter (fun j:Outside G=>t j=l)).map
    ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_fibreLabels (G:Finset I) (t:Outside G→K) (l:K) (i:I) :
    i∈fibreLabels G t l ↔ ∃ j:Outside G,j.val=i ∧ t j=l := by
  classical
  simp [fibreLabels,and_comm]

theorem fibreLabels_subset (G:Finset I) (t:Outside G→K) (l:K) :
    fibreLabels G t l ⊆ Finset.univ \ G := by
  intro i hi
  obtain ⟨j,rfl,_⟩ := (mem_fibreLabels G t l i).mp hi
  exact j.property

theorem fibreLabels_card (G:Finset I) (t:Outside G→K) (l:K) :
    (fibreLabels G t l).card=Nat.card {j:Outside G // t j=l} := by
  classical
  rw [fibreLabels,Finset.card_map,Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]

noncomputable def fibreComplement (G:Finset I) (t:Outside G→K) (l:K) :
    Finset I := (Finset.univ \ G) \ fibreLabels G t l

theorem fibreComplement_card (G:Finset I) (t:Outside G→K) (l:K) :
    (fibreComplement G t l).card+(fibreLabels G t l).card =
      Fintype.card I-G.card := by
  have hs := fibreLabels_subset G t l
  have hc := Finset.card_le_card hs
  rw [fibreComplement,Finset.card_sdiff,Finset.inter_eq_left.mpr hs]
  simp only [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ] at *
  omega

def laneSection (L:Submodule K (Q→K)) (k:P→K) :
    Submodule K (Matrix Q P K) := L.map (outerRightLin k)

theorem laneSection_colAggregate (L:Submodule K (Q→K)) (k:P→K) (hk:k≠0) :
    colAggregate (laneSection L k)=L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨A,⟨eta,heta,rfl⟩,p,rfl⟩
    change (fun q=>eta q*k p)∈L
    have hh := L.smul_mem (k p) heta
    convert hh using 1
    funext q
    simp [mul_comm]
  · intro eta heta
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hk
    have hA : outerRightLin k ((k p)⁻¹ • eta)∈laneSection L k :=
      ⟨_,L.smul_mem _ heta,rfl⟩
    apply Submodule.subset_span
    refine ⟨_,hA,p,?_⟩
    funext q
    change eta q=((k p)⁻¹*eta q)*k p
    field_simp

theorem laneSection_output_rowbank (L:Submodule K (Q→K)) (k:P→K)
    (C:Matrix Q P K) (hC:C∈laneSection L k) (A:Matrix S Q K) :
    A*C∈(outerRightLin (K:=K) (P:=S) k).range := by
  obtain ⟨eta,heta,rfl⟩ := hC
  refine ⟨A.mulVec eta,?_⟩
  ext s p
  change (∑ q,A s q*eta q)*k p=∑ q,A s q*(eta q*k p)
  simp_rw [Finset.sum_mul,mul_assoc]

theorem linearForm_ker_finrank_two (f:(Q→K)→ₗ[K] K) (hf:f≠0)
    (hq:Fintype.card Q=3) : Module.finrank K f.ker=2 := by
  have hd := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hf),finrank_top,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,hq] at hd
  omega

theorem fibre_complement_support
    {T:MatrixTape K P Q S I} (H:Submodule K (P→K)) (G:Finset I)
    (hG:planeGroup T H G) (k:P→K) (hk:k∈laneAnnihilator H)
    (u t:Outside G→K) (hu:∀ j,u j≠0)
    (hsep:∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j)
    (j0:Outside G) :
    supported T.rotate (fibreComplement G t (t j0))
      (laneSection (exteriorMaskLin T G k j0).ker k) := by
  classical
  intro C hC i hi
  obtain ⟨eta,heta,rfl⟩ := hC
  change T.alpha (outerColumnLin eta k) i=0
  by_cases hiG:i∈G
  · exact alpha_plane_zero T H G hG k hk eta i hiG
  · have hjmem: i∈fibreLabels G t (t j0) := by
      by_contra hnot
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hiG⟩,hnot⟩)
    obtain ⟨j,hji,hjt⟩ := (mem_fibreLabels G t (t j0) i).mp hjmem
    subst i
    have hφ := LinearMap.congr_fun (hsep j j0 hjt) eta
    change (u j)⁻¹*exteriorMaskLin T G k j eta=
      (u j0)⁻¹*exteriorMaskLin T G k j0 eta at hφ
    rw [LinearMap.mem_ker.mp heta,mul_zero] at hφ
    rw [←exteriorMaskLin_apply T G k j eta]
    exact (mul_eq_zero.mp hφ).resolve_left (inv_ne_zero (hu j))

theorem fibreLabels_le_five [Nonempty Q] [Nonempty S] [Nonempty P]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (u t:Outside G→K) (hu:∀ j,u j≠0)
    (hsep:∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j)
    (j0:Outside G) (hj0:exteriorMaskLin T G k j0≠0) :
    (fibreLabels G t (t j0)).card≤5 := by
  by_contra hm
  let E := laneSection (exteriorMaskLin T G k j0).ker k
  let D := fibreComplement G t (t j0)
  have hD : supported T.rotate D E := fibre_complement_support H G hG k hk u t hu hsep j0
  have hcol : Module.finrank K (colAggregate E)=2 := by
    rw [laneSection_colAggregate _ _ hk0]
    exact linearForm_ker_finrank_two _ hj0 hq
  have hc:=native_col_mass hT.rotate D E hD
  rw [hs,hcol] at hc
  have he:=fibreComplement_card G t (t j0)
  rw [h9] at he
  change D.card+(fibreLabels G t (t j0)).card=Fintype.card I-9 at he
  have hD6 : D.card=6 := by omega
  have hcard : D.card=Fintype.card S*Module.finrank K (colAggregate E) := by
    rw [hD6,hs,hcol]
  have hw := local_col_output_saturation E (fun C _ A=>hT.rotate.mul_cycleAC A C)
    D hD hcard (outerRightLin (K:=K) (P:=S) k).range (laneSection_output_rowbank _ _)
  have hpoint : colPoint T.reverse k D := by
    intro i hi s
    obtain ⟨v,hv⟩:=hw i hi
    refine ⟨v s,fun p=>?_⟩
    change T.W i s p=v s*k p
    exact (congrFun (congrFun hv s) p).symm
  have hh:=weak_point4 hT.reverse hp hs hq hr k hk0 D hpoint
  omega

#print axioms fibreLabels_card
#print axioms fibreComplement_card
#print axioms laneSection_colAggregate
#print axioms fibre_complement_support
#print axioms fibreLabels_le_five
end M3SharpPlane
