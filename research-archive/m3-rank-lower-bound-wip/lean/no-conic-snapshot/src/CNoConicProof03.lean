import CNoConicProof01
import CNoConicProof02
import FullPointFiveCapacity
import CyclicPlaneProbe
import ExactPlaneEight
import GenericAvoidance
import NativeFourSupport
import StationaryRanks
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import CapacityIntegration
import SelectorRankOne

/- BEGIN ORIGINAL MinorityComplement -/

/-! Any second normal along the same source line forces a full
nine-dimensional opposite held bank in the complementary family.
The five/six dimensional small output bank yields an annihilating
native E4/E3 with a column plane; if its row aggregate were proper,
a pair of projections of the full source-line bank would contradict
native near-minimality. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem projected_rowBank_rank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (H:Submodule K (Fin 3→K)) (hH:rowOnlyBank H≤activeU T G)
    (r:Fin 3→K) (hr:r≠0) :
    Module.finrank K H≤Module.finrank K (labelSpan (K:=K) (fun i=>leftApply r (T.U i)) G) := by
  classical
  have he : (activeU T G).map (leftApply r)=labelSpan (K:=K) (fun i=>leftApply r (T.U i)) G := by
    unfold activeU labelSpan
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨T.U i,⟨i,rfl⟩,rfl⟩
  have hle:H≤(activeU T G).map (leftApply r) := by
    intro v hv
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hr
    let a:Fin 3→K:=Pi.single p (r p)⁻¹
    refine ⟨Matrix.vecMulVec a v,hH (fun j=>?_),?_⟩
    · change (fun k=>a j*v k)∈H
      exact Submodule.smul_mem _ _ hv
    · rw [leftApply_eq_vecMul]
      funext j
      simp [Matrix.vecMul,Matrix.vecMulVec_apply,a,Pi.single_apply,dotProduct,← mul_assoc,hp]
  rw [← he]
  exact Submodule.finrank_mono hle

theorem rowBank_from_transposed_columnBank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (H:Submodule K (Fin 3→K))
    (hH:columnBank H≤activeU T.rotate G) :
    rowOnlyBank H≤activeU T.reverse.rotate G := by
  intro M hM
  have hT : M.transpose∈activeU T.rotate G := hH (fun p=>by exact hM p)
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have he:(activeU T.rotate G).map tr=activeU T.reverse.rotate G := by
    unfold activeU
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨T.V i,⟨i,rfl⟩,rfl⟩
  rw [← he]
  exact ⟨M.transpose,hT,Matrix.transpose_transpose M⟩

theorem complement_full_V_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E)
    (hd:Module.finrank K E=3 ∨ Module.finrank K E=4)
    (hcard:G.card≤(if Module.finrank K E=3 then 11 else 13))
    (p:Fin 3→K) (hp:p≠0) (hcol:∀ C∈E,leftApply p C=0)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hHmass:columnBank H≤activeU T.rotate G) :
    activeV T G=⊤ := by
  classical
  have hrow:rowAggregate E=⊤ := by
    by_contra hn
    obtain ⟨x,_,hx⟩:=exists_mem_notMem_of_lt (lt_of_le_of_ne le_top hn)
    obtain ⟨l,hl,hlE⟩:=Submodule.exists_le_ker_of_notMem hx
    obtain ⟨r,hr⟩:=dotLin_surjective l
    have hr0:r≠0 := by intro hz; exact hl (by rw [← hr,hz]; simp [dotLin])
    let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    let E' := E.map tr
    have hdim := (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq
    change Module.finrank K E=Module.finrank K E' at hdim
    have hE':supported T.reverse.rotate G E' := by
      rintro M ⟨C,hC,rfl⟩ i hi
      change T.reverse.rotate.gamma C.transpose i=0
      rw [transpose_gamma]
      exact hE C hC i hi
    have hcol':∀ C∈E',leftApply r C=0 := by
      rintro M ⟨C,hC,rfl⟩
      funext j
      have hh:=LinearMap.mem_ker.mp (hlE (show (fun k=>C j k)∈rowAggregate E from Submodule.subset_span ⟨C.transpose,⟨C,hC,rfl⟩,j,rfl⟩))
      rw [← hr] at hh
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin,tr] using hh
    have hrow':∀ C∈E',leftApply p C.transpose=0 := by
      rintro M ⟨C,hC,rfl⟩
      change leftApply p C.transpose.transpose=0
      rw [Matrix.transpose_transpose]
      exact hcol C hC
    have hquot:=projected_rowBank_rank T.reverse.rotate G H (rowBank_from_transposed_columnBank T G H hHmass) r hr0
    rw [hH] at hquot
    exact native_double_plane_support_two_pivots_far h.reverse.rotate hI G E' hE' (by rwa [← hdim]) (by rwa [← hdim]) r p hr0 hp hcol' hrow' hquot
  have he:=row_mass_to_V h G E hE
  rw [hrow,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  apply Submodule.eq_top_of_finrank_eq
  have hdV:=Submodule.finrank_le (activeV T G)
  simp [Module.finrank_matrix] at hdV ⊢
  omega

#print axioms projected_rowBank_rank
#print axioms rowBank_from_transposed_columnBank
#print axioms complement_full_V_bank
end M3NoConic
/- END ORIGINAL MinorityComplement -/
/- BEGIN ORIGINAL FullColumnCapacity -/

/-! Transpose the already verified full-row four/five capacities to a
literal U bank containing one full physical column pointbank. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem full_column_capacity_transport
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (s:Fin 3→K)
    (G:Finset I) (hbank:pointBank s≤activeU T G) :
    ∃ M:Submodule K (Matrix (Fin 3) (Fin 3) K),
      Module.finrank K M=Module.finrank K (activeU T G) ∧
      rowOnlyBank (K∙s)≤M ∧
      ∀ i∈G,T.reverse.rotate.V i∈M := by
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let M := (activeU T G).map tr
  have he := (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective (activeU T G)).finrank_eq
  refine ⟨M,he.symm,?_,?_⟩
  · intro A hA
    have hh : A.transpose∈pointBank s := hA
    exact Submodule.mem_map.mpr ⟨A.transpose,hbank hh,by simp [tr]⟩
  · intro i hi
    exact Submodule.mem_map.mpr ⟨T.U i,activeU_mem T G i hi,rfl⟩

theorem full_column_four_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (s:Fin 3→K) (hs:s≠0) (G:Finset I)
    (hbank:pointBank s≤activeU T G) (h4:Module.finrank K (activeU T G)≤4) :
    G.card≤5 := by
  obtain ⟨M,hM,hrow,hG⟩ := full_column_capacity_transport s G hbank
  exact exact_fullrow_four_capacity h.reverse.rotate hI s hs M hrow (hM.trans_le h4) G hG

theorem full_column_five_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (s:Fin 3→K) (hs:s≠0) (G:Finset I)
    (hbank:pointBank s≤activeU T G) (h5:Module.finrank K (activeU T G)≤5) :
    G.card≤8 := by
  obtain ⟨M,hM,hrow,hG⟩ := full_column_capacity_transport s G hbank
  exact exact_fullrow_five_capacity h.reverse.rotate hI s hs M hrow (hM.trans_le h5) G hG

#print axioms full_column_capacity_transport
#print axioms full_column_four_capacity
#print axioms full_column_five_capacity
end M3NoConic
/- END ORIGINAL FullColumnCapacity -/
/- BEGIN ORIGINAL ThinProjectionBudget -/

/-! Dimension of a literal held bank after quotienting a full native
pointbank, and the irrelevant-projection Sylvester budget on a
generic supported slice. These are native linear-algebra identities. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem quotient_bank_dimension
    (T:MatrixTape K P Q S I) (G:Finset I) (N:Submodule K (Matrix P Q K))
    (hN:N≤activeU T G)
    (π:Matrix P Q K→ₗ[K] Matrix P Q K)
    (hzero:∀ M∈N,π M=0) (hdiff:∀ M,M-π M∈N) :
    Module.finrank K (activeU T G)=Module.finrank K N+
      Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G) := by
  let A:=activeU T G
  let Z:=A.map π
  have hZA:Z≤A := by
    rintro _ ⟨M,hM,rfl⟩
    have hh := A.sub_mem hM (hN (hdiff M))
    rw [sub_sub_cancel] at hh
    exact hh
  have hsup:A=N⊔Z := by
    apply le_antisymm
    · intro M hM
      apply Submodule.mem_sup.mpr
      refine ⟨M-π M,hdiff M,π M,?_,sub_add_cancel _ _⟩
      change π M∈A.map π
      exact ⟨M,hM,rfl⟩
    · exact sup_le hN hZA
  have hinf:N⊓Z=⊥ := by
    apply bot_unique
    intro M hM
    obtain ⟨X,hX,hXe⟩ := hM.2
    have hh := hzero _ (hdiff X)
    rw [map_sub] at hh
    have hπ := sub_eq_zero.mp hh
    rw [hXe,hzero M hM.1] at hπ
    change M=0
    exact hπ
  have he := Submodule.finrank_sup_add_finrank_inf_eq N Z
  rw [← hsup,hinf,finrank_bot,add_zero] at he
  have hZ : Z=labelSpan (K:=K) (fun i=>π (T.U i)) G := by
    unfold Z A activeU labelSpan
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨T.U i,⟨i,rfl⟩,rfl⟩
  rw [hZ] at he
  exact he

theorem irrelevant_U_projection_budget
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (C:Matrix P S K) (G:Finset I) (hγ:∀ i∈G,T.gamma C i≠0)
    (hγ0:∀ i∉G,T.gamma C i=0)
    (π:Matrix P Q K→ₗ[K] Matrix P Q K)
    (hfix:∀ B:Matrix S Q K,π (C*B)=0) :
    Module.finrank K (activeV T G)+
      Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)≤G.card := by
  classical
  let W := weightMap (fun i:{i//i∈G}=>T.gamma C i.val)
  let F:=W.comp (betaRestrict T G)
  let B:=bankMap (K:=K) (fun i:{i//i∈G}=>π (T.U i.val))
  have hW : Function.Injective W :=
    weightMap_injective (fun i:{i//i∈G}=>T.gamma C i.val) (fun i=>hγ i i.property)
  have hF : Module.finrank K F.range=Module.finrank K (activeV T G) := by
    have hh := (Submodule.equivMapOfInjective W hW (betaRestrict T G).range).finrank_eq
    rw [← LinearMap.range_comp,betaRestrict_finrank] at hh
    exact hh.symm
  have hB : B.range=labelSpan (K:=K) (fun i=>π (T.U i)) G := bankMap_range _
  have hcomp:B.comp F=0 := by
    ext X p q
    have hh := congrArg π (h.mul_cycleCB C X)
    rw [map_sum] at hh
    simp_rw [map_smul] at hh
    rw [hfix X] at hh
    have he : (∑ j:{j//j∈G},(T.beta X j.val*T.gamma C j.val) • π (T.U j.val))=0 := by
      calc
        _ = ∑ j∈G,(T.beta X j*T.gamma C j) • π (T.U j) :=
          (Finset.sum_subtype G (fun _=>Iff.rfl) _).symm
        _ = ∑ j,(T.beta X j*T.gamma C j) • π (T.U j) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j hj hnot
          rw [hγ0 j hnot,mul_zero,zero_smul]
        _ = 0 := hh
    change (∑ j:{j//j∈G},(T.gamma C j.val*T.beta X j.val) • π (T.U j.val)) p q=0
    simp_rw [mul_comm (T.gamma C _)]
    exact congrFun (congrFun he p) q
  have hh := sylvester_dim F B
  rw [hF,hB,hcomp,LinearMap.range_zero,finrank_bot,add_zero,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  exact hh

#print axioms quotient_bank_dimension
#print axioms irrelevant_U_projection_budget
end M3NoConic
/- END ORIGINAL ThinProjectionBudget -/
/- BEGIN ORIGINAL ThinCountCore -/

/-! Exact thin residual support counts, before elimination of the
nine-label complementary test family. The projection quotient is
handled on literal factors using graph deletion and no-coloop. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem literal_span_erase_eq
    (u:I→Matrix (Fin 3) (Fin 3) K) (G:Finset I) (i:I)
    (hi:i∈G) (hm:u i∈labelSpan (K:=K) u (G.erase i)) :
    labelSpan (K:=K) u (G.erase i)=labelSpan (K:=K) u G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨⟨j,Finset.mem_of_mem_erase j.property⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj:j.val=i
    · simpa [hj] using hm
    · exact Submodule.subset_span ⟨⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩,rfl⟩

theorem thin_equality_all_literal_V_in_plane
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E) (hγ:∀ i∈G,T.gamma C i≠0)
    (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2) (hrow:R≤rowAggregate E)
    (π:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hfix:∀ C∈E,∀ B:Matrix (Fin 3) (Fin 3) K,π (C*B)=0)
    (heq:G.card-Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)=6) :
    ∀ i∈G,(T.V i).transpose∈columnBank R := by
  classical
  intro i hi
  let w:I→Matrix (Fin 3) (Fin 3) K:=fun j=>π (T.U j)
  have hno : w i∈labelSpan (K:=K) w (G.erase i) :=
    irrelevant_projection_no_coloop h C G hγ (hE C hC)
      (fun j hj=>minimal_U_nonzero (exact_minimal21 h.rotate hI) j) π (hfix C hC) i hi
  have he := literal_span_erase_eq w G i hi hno
  obtain ⟨D,hD,hli,hspan⟩ := literal_basis_subset (K:=K) w (G.erase i)
  have hD' : D⊆G := hD.trans (Finset.erase_subset _ _)
  have hiD : i∉D := fun hn=>(Finset.notMem_erase i G) (hD hn)
  have hdim := finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) w D)=Fintype.card {i//i∈D} at hdim
  rw [hspan,he,Fintype.card_coe] at hdim
  obtain ⟨T',hT',hE',hV⟩ := graph_delete_projected_basis h E G D hE π hfix hli
  let G' := (G\D).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3×Fin 3))
  have hG':G'.card=6 := by
    rw [show G'.card=(G\D).card from by simp [G'],Finset.card_sdiff,Finset.inter_eq_left.mpr hD',← hdim]
    exact heq
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E' := E.map tr
  let T'' := T'.reverse.rotate
  have hE'' : supported T'' G' E' := by
    rintro M ⟨B,hB,rfl⟩ j hj
    change T'.reverse.rotate.gamma B.transpose j=0
    rw [transpose_gamma]
    exact hE' B hB j hj
  have hle : columnBank R≤activeU T'' G' := by
    apply le_trans ?_ (columnBank_le_activeU hT'.reverse.rotate G' E' hE'')
    intro M hM j
    exact hrow (hM j)
  have hd:Module.finrank K (columnBank (Q:=Fin 3) R)=6 := by rw [columnBank_finrank,Fintype.card_fin,hR]
  have hdim' := activeU_finrank_le T'' G'
  have heq' : columnBank R=activeU T'' G' :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hh := activeU_mem T'' G' (Sum.inl i)
    (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hiD⟩,rfl⟩)
  rw [← heq'] at hh
  change (T'.V (Sum.inl i)).transpose∈columnBank R at hh
  rwa [hV i hiD] at hh

theorem thin_residual_core_counts
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (h10:G.card≤10)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E) (hγ:∀ i∈G,T.gamma C i≠0)
    (s:Fin 3→K) (hs:s≠0)
    (hbank:pointBank s≤activeU T G)
    (hfix:∀ C∈E,∀ B:Matrix (Fin 3) (Fin 3) K,C*B∈pointBank s)
    (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2) (hrow:R≤rowAggregate E) :
    (G.card=8 ∧ Module.finrank K (activeU T G)=5 ∧
      ∀ i∈G,(T.V i).transpose∈columnBank R) ∨
    (G.card=10 ∧ Module.finrank K (activeU T G)=6 ∧ Module.finrank K (activeV T G)≤7) := by
  classical
  let N := pointBank (Q:=Fin 3) s
  obtain ⟨π,hπzero,hπdiff⟩ := exists_test_complement_map N
  let w := Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)
  have hN3:Module.finrank K N=3 := by
    unfold N pointBank
    rw [columnBank_finrank,Fintype.card_fin,finrank_span_singleton hs,mul_one]
  have hdim := quotient_bank_dimension T G N hbank π hπzero hπdiff
  rw [hN3] at hdim
  change Module.finrank K (activeU T G)=3+w at hdim
  have hπfix : ∀ C∈E,∀ B:Matrix (Fin 3) (Fin 3) K,π (C*B)=0 :=
    fun C hC B=>hπzero _ (hfix C hC B)
  have hbudget := irrelevant_U_projection_budget h C G hγ (hE C hC) π (hπfix C hC)
  change Module.finrank K (activeV T G)+w≤G.card at hbudget
  have hVmass := row_mass_to_V h G E hE
  have hrowd := Submodule.finrank_mono hrow
  rw [Fintype.card_fin] at hVmass
  have hV6:6≤Module.finrank K (activeV T G) := by omega
  have hw2:2≤w := by
    by_contra! hsmall
    have hc := full_column_four_capacity h hI s hs G hbank (by omega)
    omega
  have h8:8≤G.card := by omega
  have hexclude (hn:9≤G.card) : G.card-w≠6 := by
    intro he
    have hh := thin_equality_all_literal_V_in_plane h hI G E hE C hC hγ R hR hrow π hπfix he
    have hc := exact_plane_capacity8 h.reverse.rotate hI R hR G hh
    omega
  by_cases hn8:G.card=8
  · have hw:w=2 := by omega
    exact Or.inl ⟨hn8,by omega,thin_equality_all_literal_V_in_plane h hI G E hE C hC hγ R hR hrow π hπfix (by omega)⟩
  by_cases hn9:G.card=9
  · have hw:w=2 := by
      have hh := hexclude (by omega)
      omega
    have hh := full_column_five_capacity h hI s hs G hbank (by omega)
    omega
  · have hn10:G.card=10 := by omega
    have hw3:3≤w := by
      by_contra! hw
      have hh := full_column_five_capacity h hI s hs G hbank (by omega)
      omega
    have hw:w=3 := by have hh := hexclude (by omega); omega
    exact Or.inr ⟨hn10,by omega,by omega⟩

#print axioms literal_span_erase_eq
#print axioms thin_equality_all_literal_V_in_plane
#print axioms thin_residual_core_counts
end M3NoConic
/- END ORIGINAL ThinCountCore -/
/- BEGIN ORIGINAL ThinFamily -/
/-! All-label support, generic nonzero coefficients, and exact
thin two-dimensional test spaces expressed without choosing coordinates. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem supported_generic_coefficient_slice
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hcoeff:∀ i∈G,coeffForm T E i≠0) :
    ∃ C∈E,∀ i∈G,T.gamma C i≠0 := by
  classical
  let L : {i//i∈G}→Submodule K E := fun i=>(coeffForm T E i.val).ker
  have hL:∀ i,L i≠⊤ := fun i he=>hcoeff i.val i.property (LinearMap.ker_eq_top.mp he)
  obtain ⟨C,hC⟩:=exists_avoid_fintype L hL
  exact ⟨C.val,C.property,fun i hi hz=>hC ⟨i,hi⟩ (LinearMap.mem_ker.mpr hz)⟩

def thinFamily (s:Fin 3→K) (R:Submodule K (Fin 3→K)) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  pointBank s ⊓ rowOnlyBank R

theorem thinFamily_col_eq (s:Fin 3→K) (hs:s≠0) (R:Submodule K (Fin 3→K))
    (hR:Module.finrank K R=2) : colAggregate (thinFamily s R)=K∙s := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨C,hC,p,rfl⟩
    exact hC.1 p
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have hRne:R≠⊥ := by intro he; rw [he,finrank_bot] at hR; omega
    obtain ⟨r,hr,hr0⟩:=(Submodule.ne_bot_iff _).mp hRne
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hr0
    have htest:Matrix.vecMulVec s r∈thinFamily s R := by
      constructor
      · intro j
        exact Submodule.mem_span_singleton.mpr ⟨r j,by funext k; simp [Matrix.vecMulVec_apply,mul_comm]⟩
      · intro j
        change (fun k=>s j*r k)∈R
        exact Submodule.smul_mem _ _ hr
    have hcol : (fun k=>Matrix.vecMulVec s r k p)∈colAggregate (thinFamily s R) := Submodule.subset_span ⟨_,htest,p,rfl⟩
    have hres: (r p)⁻¹ • (fun k=>Matrix.vecMulVec s r k p)=s := by
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      rw [mul_left_comm,inv_mul_cancel₀ hp,mul_one]
    exact (congrArg (fun z=>z∈colAggregate (thinFamily s R)) hres).mp
      (Submodule.smul_mem _ _ hcol)

theorem thinFamily_row_contains (s:Fin 3→K) (hs:s≠0)
    (R:Submodule K (Fin 3→K)) : R≤rowAggregate (thinFamily s R) := by
  intro r hr
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hs
  have htest:Matrix.vecMulVec s r∈thinFamily s R := by
    constructor
    · intro j
      exact Submodule.mem_span_singleton.mpr ⟨r j,by funext k; simp [Matrix.vecMulVec_apply,mul_comm]⟩
    · intro j
      change (fun k=>s j*r k)∈R
      exact Submodule.smul_mem _ _ hr
  have hrow:(fun k=>Matrix.vecMulVec s r p k)∈rowAggregate (thinFamily s R) :=
    Submodule.subset_span ⟨(Matrix.vecMulVec s r).transpose,⟨Matrix.vecMulVec s r,htest,rfl⟩,p,rfl⟩
  have hres:(s p)⁻¹ • (fun k=>Matrix.vecMulVec s r p k)=r := by
    funext k
    simp [Matrix.vecMulVec_apply,← mul_assoc,hp]
  rw [← hres]
  exact Submodule.smul_mem _ _ hrow

theorem thinFamily_native_U_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (s:Fin 3→K) (hs:s≠0) (R:Submodule K (Fin 3→K))
    (hR:Module.finrank K R=2) (G:Finset I) (hG:supported T G (thinFamily s R)) :
    pointBank s≤activeU T G := by
  have hle:=columnBank_le_activeU h G (thinFamily s R) hG
  rw [thinFamily_col_eq s hs R hR] at hle
  exact hle

theorem thinFamily_native_projection
    (s:Fin 3→K) (R:Submodule K (Fin 3→K))
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈thinFamily s R)
    (B:Matrix (Fin 3) (Fin 3) K) : C*B∈pointBank s := by
  intro j
  have he:(fun k=>(C*B) k j)=∑ l,(B l j) • (fun k=>C k l) := by
    funext k
    simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun l _=>Submodule.smul_mem _ _ (hC.1 l))

theorem thinFamily_count
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (s:Fin 3→K) (hs:s≠0) (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2)
    (G:Finset I) (hG:supported T G (thinFamily s R)) (h10:G.card≤10)
    (hactive:∀ i∈G,coeffForm T (thinFamily s R) i≠0) :
    (G.card=8 ∧ Module.finrank K (activeU T G)=5 ∧
      ∀ i∈G,(T.V i).transpose∈columnBank R) ∨
    (G.card=10 ∧ Module.finrank K (activeU T G)=6 ∧ Module.finrank K (activeV T G)≤7) := by
  obtain ⟨C,hC,hγ⟩:=supported_generic_coefficient_slice T G (thinFamily s R) hactive
  exact thin_residual_core_counts h hI G h10 _ hG C hC hγ s hs
    (thinFamily_native_U_bank h s hs R hR G hG)
    (thinFamily_native_projection s R) R hR (thinFamily_row_contains s hs R)

#print axioms supported_generic_coefficient_slice
#print axioms thinFamily_col_eq
#print axioms thinFamily_row_contains
#print axioms thinFamily_native_U_bank
#print axioms thinFamily_native_projection
#print axioms thinFamily_count
end M3NoConic
/- END ORIGINAL ThinFamily -/
/- BEGIN ORIGINAL ComplementMasks -/

/-! Complementary normal tests on the small output bank. Its full
native row pointbank forces the complementary tests into the fixed
column plane; exact small-bank dimension gives native E4 or E3. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem normalTests_row_point_annihilator
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (p:Fin 3→K) (hN:rowOnlyBank (K∙p)≤N) :
    ∀ C∈normalTests N,leftApply p C=0 := by
  intro C hC
  apply (leftApply_zero_iff_ann_rowBank p C).mpr
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro W hW
  exact (mem_normalTests N C).mp hC W (hN hW)

theorem complementary_normal_supported
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) :
    supported T (Finset.univ\G) (normalTests (activeU T.rotate.rotate G)) := by
  intro C hC i hi
  have hiG:i∈G := by simpa using hi
  exact (mem_normalTests _ C).mp hC (T.W i) (activeU_mem T.rotate.rotate G i hiG)

theorem complementary_full_V
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (G:Finset I) (p:Fin 3→K) (hp:p≠0)
    (hN:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G)
    (hsmall:(G.card=8 ∧ Module.finrank K (activeU T.rotate.rotate G)=5) ∨
      (G.card=10 ∧ Module.finrank K (activeU T.rotate.rotate G)=6))
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hHmass:columnBank H≤activeU T.rotate (Finset.univ\G)) :
    activeV T (Finset.univ\G)=⊤ := by
  let E:=normalTests (activeU T.rotate.rotate G)
  have hdim:=normalTests_finrank (activeU T.rotate.rotate G)
  rw [Fintype.card_fin] at hdim
  change Module.finrank K E+Module.finrank K (activeU T.rotate.rotate G)=9 at hdim
  have hGcard:(Finset.univ\G).card=21-G.card := by
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI]
  have hh:(Module.finrank K E=3 ∨ Module.finrank K E=4) ∧
      (Finset.univ\G).card≤(if Module.finrank K E=3 then 11 else 13) := by
    rcases hsmall with ⟨hn,hr⟩|⟨hn,hr⟩
    · have h4:Module.finrank K E=4 := by omega
      refine ⟨Or.inr h4,?_⟩
      rw [h4,if_neg (by decide:(4:ℕ)≠3),hGcard,hn]
    · have h3:Module.finrank K E=3 := by omega
      refine ⟨Or.inl h3,?_⟩
      rw [h3,if_pos rfl,hGcard,hn]
  exact complement_full_V_bank h (by omega) _ E (complementary_normal_supported T G) hh.1 hh.2 p hp
    (normalTests_row_point_annihilator _ p hN) H hH hHmass

#print axioms normalTests_row_point_annihilator
#print axioms complementary_normal_supported
#print axioms complementary_full_V
end M3NoConic
/- END ORIGINAL ComplementMasks -/
/- BEGIN ORIGINAL ConicDiscriminant -/

/-! Characteristic-free discriminant of a ternary quadratic form, and
its singular projective vector. In characteristic two the polar
kernel vector is (f,e,d), with the zero-polar case handled separately. -/
open scoped BigOperators Matrix
namespace M3NoConic
section Algebra
variable {K:Type*} [CommRing K]

def quad (c:Fin 6→K) (x:Fin 3→K) : K :=
  c 0*x 0^2+c 1*x 1^2+c 2*x 2^2+c 3*x 0*x 1+c 4*x 0*x 2+c 5*x 1*x 2

def discriminant (c:Fin 6→K) : K :=
  4*c 0*c 1*c 2+c 3*c 4*c 5-c 0*c 5^2-c 1*c 4^2-c 2*c 3^2

def polarMatrix (c:Fin 6→K) : Matrix (Fin 3) (Fin 3) K :=
  !![2*c 0,c 3,c 4; c 3,2*c 1,c 5; c 4,c 5,2*c 2]

theorem polar_det (c:Fin 6→K) : (polarMatrix c).det=2*discriminant c := by
  simp [polarMatrix,discriminant,Matrix.det_fin_three]
  ring

theorem polar_pair (c:Fin 6→K) (x y:Fin 3→K) :
    dotProduct ((polarMatrix c).mulVec x) y=quad c (x+y)-quad c x-quad c y := by
  simp [polarMatrix,quad,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem polar_self (c:Fin 6→K) (x:Fin 3→K) :
    dotProduct ((polarMatrix c).mulVec x) x=2*quad c x := by
  simp [polarMatrix,quad,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem quad_smul (c:Fin 6→K) (a:K) (x:Fin 3→K) : quad c (a • x)=a^2*quad c x := by
  simp [quad]
  ring

theorem quad_translate_singular (c:Fin 6→K) (v x:Fin 3→K) (a:K)
    (hv:quad c v=0) (hpolar:(polarMatrix c).mulVec v=0) :
    quad c (x+a • v)=quad c x := by
  have hh := polar_pair c (a • v) x
  rw [Matrix.mulVec_smul,hpolar,smul_zero,zero_dotProduct,quad_smul,hv,mul_zero,sub_zero] at hh
  rw [add_comm]
  exact sub_eq_zero.mp hh.symm

end Algebra

variable {K:Type*} [Field K]

theorem singular_vector_of_discriminant_zero [IsAlgClosed K]
    (c:Fin 6→K) (hd:discriminant c=0) :
    ∃ v:Fin 3→K,v≠0 ∧ quad c v=0 ∧ (polarMatrix c).mulVec v=0 := by
  classical
  by_cases h2:(2:K)=0
  · by_cases hcross:c 3=0∧c 4=0∧c 5=0
    · have hP:polarMatrix c=0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [polarMatrix,h2,hcross.1,hcross.2.1,hcross.2.2]
      by_cases ha:c 0=0
      · refine ⟨![1,0,0],?_,?_,?_⟩
        · intro he
          exact (one_ne_zero (α:=K)) (by simpa using congrFun he (0:Fin 3))
        · simp [quad,ha,hcross.1,hcross.2.1,hcross.2.2]
        · rw [hP,Matrix.zero_mulVec]
      · obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(c 1)/(c 0)) (n:=2) (by decide)
        refine ⟨![x,1,0],?_,?_,?_⟩
        · intro he
          exact (one_ne_zero (α:=K)) (by simpa using congrFun he (1:Fin 3))
        · simp [quad,hcross.1,hcross.2.1,hcross.2.2,hx]
          field_simp
          <;> ring
        · rw [hP,Matrix.zero_mulVec]
    · let v : Fin 3→K := ![c 5,c 4,c 3]
      have hv:v≠0 := by
        intro he
        apply hcross
        refine ⟨?_,?_,?_⟩
        · simpa [v] using congrFun he (2:Fin 3)
        · simpa [v] using congrFun he (1:Fin 3)
        · simpa [v] using congrFun he (0:Fin 3)
      have hp:(polarMatrix c).mulVec v=0 := by
        funext i
        fin_cases i <;> simp [polarMatrix,v,Matrix.mulVec,dotProduct,Fin.sum_univ_three,h2] <;>
          ring_nf <;> simp [h2]
      have hq:quad c v=discriminant c := by
        have hh : quad c v-discriminant c=2*(c 0*c 5^2+c 1*c 4^2+c 2*c 3^2+c 3*c 4*c 5-2*c 0*c 1*c 2) := by
          simp [quad,discriminant,v]
          ring
        rw [h2,zero_mul] at hh
        exact sub_eq_zero.mp hh
      exact ⟨v,hv,hq.trans hd,hp⟩
  · have hdet:(polarMatrix c).det=0 := by rw [polar_det,hd,mul_zero]
    have hker : ((polarMatrix c).mulVecLin).ker≠⊥ := by
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      rw [Matrix.det_mulVecLin]
      exact hdet
    obtain ⟨v,hv,hvn⟩ := (Submodule.ne_bot_iff _).mp hker
    have hP:(polarMatrix c).mulVec v=0 := LinearMap.mem_ker.mp hv
    have hq := polar_self c v
    rw [hP,zero_dotProduct] at hq
    exact ⟨v,hvn,(mul_eq_zero.mp hq.symm).resolve_left h2,hP⟩

#print axioms polar_det
#print axioms polar_pair
#print axioms quad_translate_singular
#print axioms singular_vector_of_discriminant_zero
end M3NoConic
/- END ORIGINAL ConicDiscriminant -/
/- BEGIN ORIGINAL ConicFactor -/

/-! A nonzero ternary conic with zero discriminant is a product of two
nonzero physical linear forms, all characteristics. Choose a nonzero
singular vector and project parallel to it to a coordinate plane. -/
open scoped BigOperators Matrix
namespace M3NoConic
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem binary_quadratic_factor (a b c:K) :
    ∃ p q r s:K,∀ x y:K,a*x^2+b*x*y+c*y^2=(p*x+q*y)*(r*x+s*y) := by
  by_cases ha:a=0
  · exact ⟨0,1,b,c,fun x y=>by rw [ha]; ring⟩
  let f := Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
  have hd:f.degree≠0 := by
    change (Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c).degree≠0
    rw [Polynomial.degree_quadratic ha]
    norm_num
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root f hd
  change f.eval t=0 at ht
  simp [f] at ht
  refine ⟨1,-t,a,b+a*t,?_⟩
  intro x y
  linear_combination y^2*ht

theorem quad_coeff_zero (c:Fin 6→K) (h:∀ x,quad c x=0) : c=0 := by
  have h0 := h ![1,0,0]
  have h1 := h ![0,1,0]
  have h2 := h ![0,0,1]
  have h3 := h ![1,1,0]
  have h4 := h ![1,0,1]
  have h5 := h ![0,1,1]
  simp [quad] at h0 h1 h2 h3 h4 h5
  simp [h0,h1,h2] at h3 h4 h5
  funext i
  fin_cases i <;> assumption

def diffRow (v:Fin 3→K) (k j:Fin 3) : Fin 3→K :=
  Pi.single j 1-(v j/v k) • Pi.single k 1

theorem diffRow_dot (v x:Fin 3→K) (k j:Fin 3) :
    dotProduct (diffRow v k j) x=x j-(v j/v k)*x k := by
  rw [diffRow,sub_dotProduct,smul_dotProduct]
  simp [dotProduct,Pi.single_apply]

theorem factor_using_coordinate_plane (c:Fin 6→K) (v:Fin 3→K)
    (k i j:Fin 3) (hk:v k≠0)
    (hv:quad c v=0) (hpolar:(polarMatrix c).mulVec v=0)
    (a b d:K)
    (hplane:∀ y:Fin 3→K,y k=0→quad c y=a*y i^2+b*y i*y j+d*y j^2) :
    ∃ p q:Fin 3→K,∀ x,quad c x=dotProduct p x*dotProduct q x := by
  obtain ⟨a₁,a₂,b₁,b₂,hfac⟩ := binary_quadratic_factor a b d
  let p:=a₁ • diffRow v k i+a₂ • diffRow v k j
  let q:=b₁ • diffRow v k i+b₂ • diffRow v k j
  refine ⟨p,q,?_⟩
  intro x
  let y:=x+(-(x k/v k)) • v
  have hy:y k=0 := by
    change x k+(-(x k/v k))*v k=0
    rw [neg_mul,div_mul_cancel₀ _ hk,add_neg_cancel]
  have he:quad c y=quad c x := quad_translate_singular c v x (-(x k/v k)) hv hpolar
  have hdiff (l:Fin 3):y l=dotProduct (diffRow v k l) x := by
    change x l+(-(x k/v k))*v l=_
    rw [diffRow_dot]
    ring
  rw [← he,hplane y hy,hfac,hdiff i,hdiff j]
  simp [p,q,add_dotProduct,smul_dotProduct]

theorem zero_discriminant_factor (c:Fin 6→K) (hc:c≠0)
    (hd:discriminant c=0) :
    ∃ p q:Fin 3→K,p≠0 ∧ q≠0 ∧ ∀ x,quad c x=dotProduct p x*dotProduct q x := by
  obtain ⟨v,hv,hqv,hpolar⟩ := singular_vector_of_discriminant_zero c hd
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  have hfac : ∃ p q:Fin 3→K,∀ x,quad c x=dotProduct p x*dotProduct q x := by
    fin_cases k
    · exact factor_using_coordinate_plane c v 0 1 2 hk hqv hpolar (c 1) (c 5) (c 2)
        (fun y hy=>by simp [quad,hy]; ring)
    · exact factor_using_coordinate_plane c v 1 0 2 hk hqv hpolar (c 0) (c 4) (c 2)
        (fun y hy=>by simp [quad,hy]; ring)
    · exact factor_using_coordinate_plane c v 2 0 1 hk hqv hpolar (c 0) (c 3) (c 1)
        (fun y hy=>by simp [quad,hy]; ring)
  obtain ⟨p,q,hpq⟩ := hfac
  refine ⟨p,q,?_,?_,hpq⟩
  · intro hp
    apply hc
    exact quad_coeff_zero c (fun x=>by rw [hpq,hp,zero_dotProduct,zero_mul])
  · intro hq
    apply hc
    exact quad_coeff_zero c (fun x=>by rw [hpq,hq,zero_dotProduct,mul_zero])

def productCoefficients (p q:Fin 3→K) : Fin 6→K :=
  ![p 0*q 0,p 1*q 1,p 2*q 2,p 0*q 1+p 1*q 0,p 0*q 2+p 2*q 0,p 1*q 2+p 2*q 1]

theorem quad_productCoefficients (p q x:Fin 3→K) :
    quad (productCoefficients p q) x=dotProduct p x*dotProduct q x := by
  simp [quad,productCoefficients,dotProduct,Fin.sum_univ_three]
  ring

theorem discriminant_productCoefficients (p q:Fin 3→K) :
    discriminant (productCoefficients p q)=0 := by
  simp [discriminant,productCoefficients]
  ring

#print axioms binary_quadratic_factor
#print axioms quad_coeff_zero
#print axioms factor_using_coordinate_plane
#print axioms zero_discriminant_factor
#print axioms discriminant_productCoefficients
end M3NoConic
/- END ORIGINAL ConicFactor -/
/- BEGIN ORIGINAL CrossFlatten -/

/-! If all literal U maps are rank one, the crossed six-index flattening
of matrix multiplication has rank 27 and every literal term contributes
one dyad. This is independent of border rank and of any conic claim. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3PlaneFilter
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem all_U_outer_tape_requires_twenty_seven
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (houter:∀ i,∃ a b:Fin 3→K,T.U i=Matrix.vecMulVec a b) :
    27≤Fintype.card I := by
  classical
  choose a b hab using houter
  let J := Fin 3 × Fin 3 × Fin 3
  let F : Matrix J I K := fun j i=>a i j.1*T.V i j.2.1 j.2.2
  let G : Matrix I J K := fun i j=>b i j.2.1*T.W i j.2.2 j.1
  have he : F*G=1 := by
    ext x y
    obtain ⟨p,q,s⟩ := x
    obtain ⟨p',q',s'⟩ := y
    change (∑ i,(a i p*T.V i q s)*(b i q'*T.W i s' p'))=(1:Matrix J J K) (p,q,s) (p',q',s')
    have hh := h p q' q s s' p'
    simp_rw [hab,Matrix.vecMulVec_apply] at hh
    calc
      _ = ∑ i,(a i p*b i q')*T.V i q s*T.W i s' p' := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [hh]
        simp [Matrix.one_apply,Prod.ext_iff,and_assoc,and_comm,eq_comm]
  have hsurj : Function.Surjective F.mulVecLin := by
    intro x
    refine ⟨G.mulVec x,?_⟩
    change F.mulVec (G.mulVec x)=x
    rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]
  have hh := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at hh
  norm_num [J,Fintype.card_prod] at hh
  exact hh

theorem not_all_U_rank_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) : ∃ i,1<Module.finrank K (T.U i).mulVecLin.range := by
  classical
  by_contra! hsmall
  have houter : ∀ i, ∃ a b:Fin 3→K,T.U i=Matrix.vecMulVec a b := by
    intro i
    by_cases hz:T.U i=0
    · exact ⟨0,0,by rw [hz,Matrix.zero_vecMulVec]⟩
    · obtain ⟨a,b,_,_,he⟩ := matrix_rank_one_outer (T.U i) hz (hsmall i)
      exact ⟨a,b,he⟩
  have hh := all_U_outer_tape_requires_twenty_seven h houter
  omega

#print axioms all_U_outer_tape_requires_twenty_seven
#print axioms not_all_U_rank_one
end M3NoConic
/- END ORIGINAL CrossFlatten -/
