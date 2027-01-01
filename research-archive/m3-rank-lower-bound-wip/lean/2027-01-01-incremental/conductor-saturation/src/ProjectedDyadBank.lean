import ThreeFourQuotient
/-! Project a 3×4 rank-six dyad bank along a chosen second-factor node.
The projected rank is at most five by its native kernel and at least
five by Sylvester independence of any five MDS3×3 dyads. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

def projectSecondDyadBank (q:(Fin 4→K)→ₗ[K](Fin 3→K)) :
    Matrix (Fin 3) (Fin 4) K→ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun M := fun p=>q (M p)
  map_add' A B := by ext p r; exact congrFun (q.map_add (A p) (B p)) r
  map_smul' c A := by ext p r; exact congrFun (q.map_smul c (A p)) r

theorem projectSecondDyadBank_outer (q:(Fin 4→K)→ₗ[K](Fin 3→K)) (a:Fin 3→K) (b:Fin 4→K) :
    projectSecondDyadBank q (Matrix.vecMulVec a b)=Matrix.vecMulVec a (q b) := by
  ext p r
  change q (a p•b) r=a p*(q b) r
  rw [map_smul]
  rfl

theorem projected_dyad_span_eq (a:J→Fin 3→K) (b:J→Fin 4→K) (j0:J)
    (q:(Fin 4→K)→ₗ[K](Fin 3→K)) (hq:q (b j0)=0) :
    (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))).map (projectSecondDyadBank q)=
      Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a j.val) (q (b j.val))) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro X ⟨j,rfl⟩
    change projectSecondDyadBank q (Matrix.vecMulVec (a j) (b j))∈Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a j.val) (q (b j.val)))
    rw [projectSecondDyadBank_outer]
    by_cases hj:j=j0
    · subst j; rw [hq]; simp
    · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro X ⟨j,rfl⟩
    refine ⟨Matrix.vecMulVec (a j.val) (b j.val),Submodule.subset_span ⟨j.val,rfl⟩,?_⟩
    exact projectSecondDyadBank_outer q _ _

theorem projected_dyad_rank_le_five (a:J→Fin 3→K) (b:J→Fin 4→K) (j0:J)
    (ha:a j0≠0) (hb:b j0≠0)
    (hspan:Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=6)
    (q:(Fin 4→K)→ₗ[K](Fin 3→K)) (hq:q (b j0)=0) :
    Module.finrank K (Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a j.val) (q (b j.val))))≤5 := by
  let W := Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))
  let f := (projectSecondDyadBank q).comp W.subtype
  have hr : f.range=W.map (projectSecondDyadBank q) := by
    change ((projectSecondDyadBank q).comp W.subtype).range=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have he : f.range = Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a j.val) (q (b j.val))) :=
    hr.trans (projected_dyad_span_eq a b j0 q hq)
  let x : W := ⟨Matrix.vecMulVec (a j0) (b j0),Submodule.subset_span ⟨j0,rfl⟩⟩
  have hx : x≠0 := by
    intro hx
    exact rankone_dyad_ne_zero _ _ ha hb (congrArg Subtype.val hx)
  have hk : x∈f.ker := by
    change projectSecondDyadBank q (Matrix.vecMulVec (a j0) (b j0))=0
    rw [projectSecondDyadBank_outer,hq]
    simp
  have hK : 1≤Module.finrank K f.ker := by
    have hl := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem x _).mpr hk)
    rwa [finrank_span_singleton hx] at hl
  have hd := LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K W at hd
  have hW : Module.finrank K W=6 := hspan
  rw [hW] at hd
  rw [← he]
  omega

theorem card_without_node (j0:J) : Fintype.card {j // j≠j0}=Fintype.card J-1 := by
  classical
  rw [Fintype.card_subtype_compl (fun j:J=>j=j0)]
  simp

theorem selectedSpan_pair_nonprop {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (a:J→X) (ha:∀ j,a j≠0)
    (hmds:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H))
    (j k:J) (hjk:j≠k) : a k∉K∙a j := by
  intro hprop
  have hh := hmds ({j,k}:Finset J)
  have hcard : ({j,k}:Finset J).card=2 := by simp [hjk]
  rw [hcard,Nat.min_eq_right (by decide:2≤3)] at hh
  have hle : selectedSpan (K:=K) a ({j,k}:Finset J)≤K∙a j := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    rcases Finset.mem_insert.mp i.property with hi|hi
    · change a i.val∈K∙a j
      rw [hi]; exact Submodule.mem_span_singleton_self _
    · have he := Finset.mem_singleton.mp hi
      change a i.val∈K∙a j
      rwa [he]
  have he := Submodule.finrank_mono hle
  rw [finrank_span_singleton (ha j)] at he
  omega

theorem selectedSpan_MDS_nonzero {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (a:J→X) (hmds:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H)) :
    ∀ j,a j≠0 := by
  intro j hj
  have hh := hmds ({j}:Finset J)
  have he : selectedSpan (K:=K) a ({j}:Finset J)=⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    change a i.val∈(⊥:Submodule K X)
    rw [Finset.mem_singleton.mp i.property,hj]
    exact Submodule.zero_mem _
  simp [he] at hh

theorem distinct_dyads_of_first_MDS (a b:J→Fin 3→K) (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hmds:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H)) :
    ∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j) := by
  intro j k hjk hprop
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hprop
  obtain ⟨r,hr⟩ := M3Pointcap.exists_nonzero_coord (hb k)
  apply selectedSpan_pair_nonprop a ha hmds j k hjk
  refine Submodule.mem_span_singleton.mpr ⟨c*b j r/(b k r),?_⟩
  funext p
  have he := congrFun (congrFun hc p) r
  change c*(a j p*b j r)=a k p*b k r at he
  change (c*b j r/(b k r))*a j p=a k p
  field_simp [hr]
  linear_combination he

theorem projected_three_four_rank_five (a:J→Fin 3→K) (b:J→Fin 4→K) (j0:J)
    (ha : ∀ j,a j≠0) (hb : ∀ j,b j≠0) (hcount:8≤Fintype.card J)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H))
    (hbRank:∀ H:Finset J,min 4 H.card≤Module.finrank K (selectedSpan (K:=K) b H))
    (hspan:Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=6) :
    ∃ q:(Fin 4→K)→ₗ[K](Fin 3→K),q.ker=K∙b j0 ∧
      (∀ j:{j // j≠j0},q (b j.val)≠0) ∧
      (∀ H:Finset {j // j≠j0},min 3 H.card≤Module.finrank K
        (selectedSpan (K:=K) (fun j:{j // j≠j0}=>a j.val) H)) ∧
      (∀ H:Finset {j // j≠j0},min 3 H.card≤Module.finrank K
        (selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H)) ∧
      Module.finrank K (Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a j.val) (q (b j.val))))=5 := by
  classical
  obtain ⟨q,hq⟩ := quotient_four_by_line (b j0) (hb j0)
  let f : {j // j≠j0}↪J := ⟨Subtype.val,Subtype.val_injective⟩
  let a' : {j // j≠j0}→Fin 3→K := fun j=>a j.val
  let b' : {j // j≠j0}→Fin 3→K := fun j=>q (b j.val)
  have ha3 (H:Finset {j // j≠j0}) : min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a' H) := by
    rw [show a'=(fun j=>a (f j)) from rfl,selectedSpan_map_index]
    simpa using haRank (H.map f)
  have hb3 := projected_MDS_three b j0 hb hbRank q hq
  have hb' : ∀ j,b' j≠0 := selectedSpan_MDS_nonzero b' hb3
  refine ⟨q,hq,hb',ha3,hb3,?_⟩
  have hq0 : q (b j0)=0 := by
    show b j0∈q.ker
    rw [hq]
    exact Submodule.mem_span_singleton_self _
  have hle := projected_dyad_rank_le_five a b j0 (ha j0) (hb j0) hspan q hq0
  have hcount' : 5≤Fintype.card {j // j≠j0} := by rw [card_without_node]; omega
  have hc : 5≤(Finset.univ:Finset {j // j≠j0}).card := by simpa using hcount'
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq hc
  have hli := dyads_independent_le_five a' b' ha3 hb3 H hH.le
  have hr : Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>Matrix.vecMulVec (a' j.val) (b' j.val)))=5 := by
    rw [finrank_span_eq_card hli,Fintype.card_coe,hH]
  have hsub : Submodule.span K (Set.range fun j:{j // j∈H}=>Matrix.vecMulVec (a' j.val) (b' j.val))≤
      Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a' j) (b' j)) := by
    apply Submodule.span_le.mpr
    rintro X ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,rfl⟩
  have hm := Submodule.finrank_mono hsub
  change Module.finrank K (Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a' j) (b' j)))≤5 at hle
  change Module.finrank K (Submodule.span K (Set.range fun j:{j // j≠j0}=>Matrix.vecMulVec (a' j) (b' j)))=5
  omega

#print axioms projected_dyad_rank_le_five
#print axioms projected_three_four_rank_five
end M3Integration
