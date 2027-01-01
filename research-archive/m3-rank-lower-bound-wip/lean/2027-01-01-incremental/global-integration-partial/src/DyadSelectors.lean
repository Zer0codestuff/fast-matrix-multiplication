import FiniteConductorHigh

/-! Small rank-one dyad selector combinatorics, characteristic free.
Any five dyads whose two banks have full rank on every subset of
size at most three are linearly independent by Sylvester. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q J:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype J]

def evalBank (b:J→Q→K) : (Q→K)→ₗ[K] (J→K) where
  toFun x j:=dotProduct (b j) x
  map_add':=by intro x y; funext j; simp [dotProduct_add]
  map_smul':=by intro c x; funext j; simp [dotProduct_smul]

theorem evalBank_dual (b:J→Q→K) :
    dotLin.comp (evalBank b)=(bankMap b).dualMap.comp dotLin := by
  ext x c
  change dotProduct (fun j=>dotProduct (b j) x) c =
    dotProduct x (∑ j,c j • b j)
  rw [dotProduct_sum]
  change (∑ j,dotProduct (b j) x*c j)=∑ j,dotProduct x (c j • b j)
  congr 1
  funext j
  rw [dotProduct_smul,dotProduct_comm x (b j)]
  simp [mul_comm]

theorem evalBank_rank (b:J→Q→K) :
    Module.finrank K (evalBank b).range=Module.finrank K (Submodule.span K (Set.range b)) := by
  have hh := (Submodule.equivMapOfInjective _ dotLin_injective (evalBank b).range).finrank_eq
  rw [←LinearMap.range_comp,evalBank_dual,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr dotLin_surjective,Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range,bankMap_range] at hh
  exact hh

theorem small_dyad_independent (a:J→P→K) (b:J→Q→K) (hJ:Fintype.card J≤5)
    (ha:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hb:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val))) :
    LinearIndependent K (fun j=>Matrix.vecMulVec (a j) (b j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let H:=Finset.univ.filter (fun j=>c j≠0)
  have hH5:H.card≤5 := (Finset.card_le_univ H).trans hJ
  let a' : {j // j∈H}→P→K := fun j=>a j.val
  let b' : {j // j∈H}→Q→K := fun j=>b j.val
  let w : {j // j∈H}→K := fun j=>c j.val
  have hw (j:{j // j∈H}):w j≠0 := (Finset.mem_filter.mp j.property).2
  let f:=evalBank b'
  let g:({j // j∈H}→K)→ₗ[K] (P→K):=bankMap (fun j=>w j • a' j)
  have he : g.comp f=0 := by
    apply LinearMap.ext
    intro x
    funext p
    change (∑ j:{j // j∈H},dotProduct (b j.val) x • (c j.val • a j.val)) p=0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hsum : (∑ j∈H,c j • Matrix.vecMulVec (a j) (b j))=0 := by
      rw [←hc]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hjH
      have hn:c j=0:=by simpa [H] using hjH
      rw [hn,zero_smul]
    have hh := congrArg (fun M:Matrix P Q K=>M.mulVec x p) hsum
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vecMulVec_mulVec_row,Matrix.zero_mulVec,Pi.zero_apply] at hh
    have hentry (j:J):(Matrix.vecMulVec (a j) (b j)).mulVec x p=dotProduct (b j) x*a j p := by
      change (∑ q,a j p*b j q*x q)=dotProduct (b j) x*a j p
      simp_rw [mul_assoc,←Finset.mul_sum]
      change a j p*dotProduct (b j) x=dotProduct (b j) x*a j p
      ring
    simp_rw [hentry] at hh
    have he' : (∑ j∈H,c j*(dotProduct (b j) x*a j p)) =
        ∑ j:{j // j∈H},c j.val*(dotProduct (b j.val) x*a j.val p) :=
      Finset.sum_subtype H (fun _=>Iff.rfl) _
    rw [he'] at hh
    convert hh using 1
    congr 1
    funext j
    ring
  have hf : Module.finrank K f.range≥min 3 H.card := by
    rw [evalBank_rank]
    exact hb H
  have hg : Module.finrank K g.range≥min 3 H.card := by
    rw [bankMap_range,weighted_span a' w hw]
    exact ha H
  have hSyl:=sylvester_dim f g
  rw [he,LinearMap.range_zero,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hSyl
  have hzero:H.card=0 := by
    by_cases hm:H.card≤3
    · rw [Nat.min_eq_right hm] at hf hg
      omega
    · rw [Nat.min_eq_left (by omega:3≤H.card)] at hf hg
      omega
  intro j
  by_contra hj
  have hm:j∈H:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩
  have hp:=Finset.card_pos.mpr ⟨j,hm⟩
  omega

/-- A small exact rank bound on any subset (no geometric input) yields
independence of its dyads. -/
theorem small_subset_dyad_independent (a:J→P→K) (b:J→Q→K)
    (G:Finset J) (hG:G.card≤5)
    (ha:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hb:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val))) :
    LinearIndependent K (fun j:{j // j∈G}=>Matrix.vecMulVec (a j.val) (b j.val)) := by
  classical
  apply small_dyad_independent _ _ (by rwa [Fintype.card_coe])
  · intro H
    let H':Finset J:=H.map ⟨Subtype.val,Subtype.val_injective⟩
    have he : Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val.val)=
        Submodule.span K (Set.range fun j:{j // j∈H'}=>a j.val) := by
      congr 1
      ext v
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi,he⟩:=Finset.mem_map.mp j.property
        exact ⟨⟨i,hi⟩,congrArg a he⟩
    rw [he]
    simpa [H'] using ha H'
  · intro H
    let H':Finset J:=H.map ⟨Subtype.val,Subtype.val_injective⟩
    have he : Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val.val)=
        Submodule.span K (Set.range fun j:{j // j∈H'}=>b j.val) := by
      congr 1
      ext v
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi,he⟩:=Finset.mem_map.mp j.property
        exact ⟨⟨i,hi⟩,congrArg b he⟩
    rw [he]
    simpa [H'] using hb H'

/-- A separating functional supported on one coordinate of an
independent dyad family. -/
theorem independent_family_selector {X:Type*} [AddCommGroup X] [Module K X]
    (w:J→X) (hi:LinearIndependent K w) (j:J) :
    ∃ φ:Module.Dual K X,φ (w j)≠0 ∧ ∀ k≠j,φ (w k)=0 := by
  classical
  let H:=Submodule.span K (w '' (Set.univ \ {j}:Set J))
  have hn:w j∉H := by
    simpa [H] using (linearIndependent_iff_notMem_span.mp hi) j
  obtain ⟨φ,hφ,hker⟩:=Submodule.exists_le_ker_of_notMem hn
  refine ⟨φ,hφ,fun k hk=>LinearMap.mem_ker.mp (hker ?_)⟩
  exact Submodule.subset_span ⟨k,by simp [hk],rfl⟩

/-- For six points spanning a five-dimensional bank, any five of which
are independent, each chosen pair admits a selector supported exactly
on that pair. -/
theorem six_family_pair_selector {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (w:J→X) (hJ:Fintype.card J=6)
    (hspan:Module.finrank K (Submodule.span K (Set.range w))=5)
    (hlib:∀ G:Finset J,G.card≤5→LinearIndependent K (fun j:{j // j∈G}=>w j.val))
    (j k:J) (hjk:j≠k) :
    ∃ φ:Module.Dual K X,φ (w j)≠0 ∧ φ (w k)≠0 ∧ ∀ i≠j, i≠k→φ (w i)=0 := by
  classical
  let G:=Finset.univ.erase k
  have hG:G.card=5 := by simp [G,Finset.card_erase_of_mem,hJ]
  have hjG:j∈G:=Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ _⟩
  obtain ⟨φ,hφ,hφG⟩:=independent_family_selector (fun i:{i // i∈G}=>w i.val)
    (hlib G (by omega)) ⟨j,hjG⟩
  refine ⟨φ,hφ,?_,?_⟩
  · intro hk0
    let H:=Finset.univ.erase j
    have hH:H.card=5 := by simp [H,Finset.card_erase_of_mem,hJ]
    have he : Submodule.span K (Set.range fun i:{i // i∈H}=>w i.val)=
        Submodule.span K (Set.range w) := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨i.val,rfl⟩
      · rw [hspan,finrank_span_eq_card (hlib H (by omega)),Fintype.card_coe,hH]
    have hker:Submodule.span K (Set.range fun i:{i // i∈H}=>w i.val)≤φ.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      by_cases hi:i.val=k
      · simpa [hi] using hk0
      · have hiG:i.val∈G:=Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
        have hij : (⟨i.val,hiG⟩:{i // i∈G})≠⟨j,hjG⟩ :=
          fun he=>(Finset.mem_erase.mp i.property).1 (congrArg Subtype.val he)
        exact hφG _ hij
    rw [he] at hker
    exact hφ (hker (Submodule.subset_span ⟨j,rfl⟩))
  · intro i hij hik
    have hiG:i∈G:=Finset.mem_erase.mpr ⟨hik,Finset.mem_univ _⟩
    exact hφG ⟨i,hiG⟩ (fun he=>hij (congrArg Subtype.val he))

#print axioms evalBank_rank
#print axioms small_dyad_independent
#print axioms small_subset_dyad_independent
#print axioms independent_family_selector
#print axioms six_family_pair_selector
end M3Integration
