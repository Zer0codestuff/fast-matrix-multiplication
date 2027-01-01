import NativeConicMomentGauge

/-! Literal active conic groups are counted without duplicating
inactive zero labels. Rank is bounded by group cardinality, and
singleton inner image bounds transfer to physical U row capacities. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

noncomputable def activeConicGroup (g:I→Fin n) (w:I→K) (j:Fin n):Finset I := by
  classical
  exact Finset.univ.filter (fun i=>g i=j ∧ w i≠0)

noncomputable def activeConicSupport (w:I→K):Finset I := by
  classical
  exact Finset.univ.filter (fun i=>w i≠0)

theorem groupInnerMatrix_active_sum (g:I→Fin n) (w:I→K) (b c:I→Fin 3→K) (j:Fin n) :
    groupInnerMatrix g w b c j=∑ i∈activeConicGroup g w j,w i • Matrix.vecMulVec (b i) (c i) := by
  classical
  unfold groupInnerMatrix
  rw [←Finset.sum_subset (Finset.subset_univ (activeConicGroup g w j))]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_filter.mp hi).2.1,activeConicGroup]
  · intro i _ hi
    by_cases h:g i=j
    · have hw:w i=0 := by simpa [activeConicGroup,h] using hi
      simp [h,hw]
    · simp [h]

theorem groupInnerMatrix_rank_le_card (g:I→Fin n) (w:I→K) (b c:I→Fin 3→K) (j:Fin n) :
    (groupInnerMatrix g w b c j).rank≤(activeConicGroup g w j).card := by
  classical
  let G:=activeConicGroup g w j
  let A:Matrix (Fin 3) {i // i∈G} K:=fun p i=>w i.val*b i.val p
  let B:Matrix {i // i∈G} (Fin 3) K:=fun i q=>c i.val q
  have he:groupInnerMatrix g w b c j=A*B := by
    rw [groupInnerMatrix_active_sum]
    ext p q
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    change (∑ i∈G,w i*(b i p*c i q))=∑ i:{i // i∈G},w i.val*b i.val p*c i.val q
    calc
      (∑ i∈G,w i*(b i p*c i q))=∑ i:{i // i∈G},w i.val*(b i.val p*c i.val q) :=
        Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>w i*(b i p*c i q))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [he]
  have h: (A*B).rank≤Fintype.card {i // i∈G}:=(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  rwa [Fintype.card_coe] at h

theorem activeConicGroups_card_sum (g:I→Fin n) (w:I→K) :
    ∑ j,(activeConicGroup g w j).card=(activeConicSupport w).card := by
  classical
  symm
  have h:=Finset.card_eq_sum_card_fiberwise (s:=activeConicSupport w) (t:=(Finset.univ:Finset (Fin n)))
    (f:=g) (fun _ _=>Finset.mem_univ _)
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i
  simp [activeConicGroup,activeConicSupport,and_comm]

theorem activeConicGroup_singleton_image
    (g:I→Fin n) (w:I→K) (b c:I→Fin 3→K) (j:Fin n) (i:I)
    (hi:g i=j ∧ w i≠0) (hcard:(activeConicGroup g w j).card=1) (hc:c i≠0) :
    b i∈(groupInnerMatrix g w b c j).mulVecLin.range := by
  classical
  have hmem:i∈activeConicGroup g w j:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have he:activeConicGroup g w j={i} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr hmem
    · simp [hcard]
  have hG:groupInnerMatrix g w b c j=w i • Matrix.vecMulVec (b i) (c i) := by
    rw [groupInnerMatrix_active_sum,he,Finset.sum_singleton]
  obtain ⟨r,hr⟩:=M3Pointcap.exists_nonzero_coord hc
  let z:Fin 3→K:=(w i*c i r)⁻¹ • Pi.single r 1
  refine ⟨z,?_⟩
  change (groupInnerMatrix g w b c j).mulVec z=b i
  rw [hG,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  funext p
  simp [z,dotProduct_smul,single_dotProduct,dotProduct_single,Pi.smul_apply,smul_eq_mul]
  field_simp [hi.2,hr]

theorem conic_singleton_image_capacity
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hc:∀ i,w i≠0→c i≠0)
    (H:Submodule K (Fin 3→K)) (cap:Nat)
    (hcap:∀ G:Finset I,(∀ i∈G,∀ p:Fin 3,(fun q=>T.U i p q)∈H)→G.card≤cap) :
    (Finset.univ.filter (fun j=>(activeConicGroup g w j).card=1 ∧
      (groupInnerMatrix g w b c j).mulVecLin.range≤H)).card≤cap := by
  classical
  choose i hi using hact
  have hei:Function.Injective i := by
    intro j k h
    calc j=g (i j):=(hi j).1.symm
      _=g (i k):=congrArg g h
      _=k:=(hi k).1
  let J:=Finset.univ.filter (fun j=>(activeConicGroup g w j).card=1 ∧
    (groupInnerMatrix g w b c j).mulVecLin.range≤H)
  let G:=J.map ⟨i,hei⟩
  have hG:∀ l∈G,∀ p:Fin 3,(fun q=>T.U l p q)∈H := by
    intro l hl p
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hl
    have hb:b (i j)∈H := (Finset.mem_filter.mp hj).2.2
      (activeConicGroup_singleton_image g w b c j (i j) (hi j) (Finset.mem_filter.mp hj).2.1 (hc _ (hi j).2))
    change (fun q=>T.U (i j) p q)∈H
    rw [hU _ (hi j).2]
    change A (affineQuad (t (g (i j)))) p • b (i j)∈H
    exact H.smul_mem _ hb
  have h:=hcap G hG
  rw [Finset.card_map] at h
  exact h

set_option pp.fullNames true
#print axioms groupInnerMatrix_rank_le_card
#print axioms activeConicGroups_card_sum
#print axioms activeConicGroup_singleton_image
#print axioms conic_singleton_image_capacity
end M3Integration
