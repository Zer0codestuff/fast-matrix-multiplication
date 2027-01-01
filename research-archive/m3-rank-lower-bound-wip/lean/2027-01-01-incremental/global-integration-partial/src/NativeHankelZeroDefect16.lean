import HankelResponseRelation
import NativeSandwich
import RestrictedSplitLow

/-! Native canonical matched-row n16 zero-defect closure. The
inactive bank has exactly one relation, forced by the literal
restricted split lower bound, and then the singular-normal shift
obstruction applies. Physical gauge transport is a separate step. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_hankel_zeroDefect16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (G:Finset I) (hG:G.card=16) (hE:supported T G (hankelBank K))
    (a b c:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (hV:∀ i∈G,T.V i=Matrix.vecMulVec (c i) (a i))
    (ha:∀ i∈G,Matrix.vecMulVec (a i) (a i)∈hankelBank K) : False := by
  let E:=hankelBank K
  let L:=HankelNormalSpace K
  let J:={i // i∈(Finset.univ\G : Finset I)}
  have hJ:Fintype.card J=5 := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ G),Finset.card_univ,hi,hG]
  let W:J→MatThree K:=fun j=>T.W j.val
  let S:=Submodule.span K (Set.range fun j=> (W j).transpose)
  let E':=frobNormalBank S
  have hEE':E≤E' := by
    intro C hC
    apply (mem_frobNormalBank_iff S C).mpr
    have hl:S≤(frobToDual C).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [frobToDual_apply]
      exact hE C hC j.val (Finset.mem_sdiff.mp j.property).2
    intro N hN
    exact LinearMap.mem_ker.mp (hl hN)
  have hE'sup:supported T G E' := by
    intro C hC i hiG
    let j:J:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩⟩
    have hmem:(W j).transpose∈S:=Submodule.subset_span ⟨j,rfl⟩
    have hh: frobToDual C (W j).transpose=0:=(mem_frobNormalBank_iff S C).mp hC _ hmem
    rw [frobToDual_apply] at hh
    exact hh
  have hdim:=restricted_split_low_card_bound T hT E' G hE'sup a b hU
  rw [hG,Fintype.card_fin] at hdim
  change 3*Module.finrank K E'≤16 at hdim
  have heq:E=E':=Submodule.eq_of_le_of_finrank_le hEE' (by
    change Module.finrank K E'≤Module.finrank K (hankelBank K)
    rw [hankelBank_finrank];omega)
  have hS:S=L := by
    change S=frobNormalBank E
    rw [heq]
    exact (frobNormalBank_double S).symm
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  have hmap:S.map tr.toLinearMap=Submodule.span K (Set.range W) := by
    change (Submodule.span K (Set.range fun j=>(W j).transpose)).map tr.toLinearMap=_
    rw [Submodule.map_span,←Set.range_comp]
    congr 1
  have hmapL:S.map tr.toLinearMap=L := by
    rw [hS]
    apply le_antisymm
    · rintro _ ⟨N,hN,rfl⟩;exact hankelNormal_transpose_mem N hN
    · intro N hN
      exact ⟨N.transpose,hankelNormal_transpose_mem N hN,by simp [tr]⟩
  have hWspan:Submodule.span K (Set.range W)=L:=hmap.symm.trans hmapL
  have hW(j:J):W j∈L:=hWspan ▸ (Submodule.subset_span ⟨j,rfl⟩)
  let W':J→L:=fun j=>⟨W j,hW j⟩
  let bank:(J→K)→ₗ[K]L:=bankMap W'
  have hbank:Function.Surjective bank := by
    intro X
    have hX:X.val∈(bankMap (K:=K) W).range := by rw [bankMap_range,hWspan];exact X.property
    obtain ⟨d,hd⟩:=hX
    refine ⟨d,Subtype.ext ?_⟩
    change ((∑ j:J,d j • W' j : L):MatThree K)=X.val
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    change (∑ j,d j • W j)=X.val
    exact hd
  have hker1:Module.finrank K bank.ker=1 := by
    have h:=LinearMap.finrank_range_add_finrank_ker bank
    rw [LinearMap.range_eq_top.mpr hbank,finrank_top,Module.finrank_fintype_fun_eq_card,hJ] at h
    change Module.finrank K (frobNormalBank (hankelBank K))+Module.finrank K bank.ker=5 at h
    rw [hankelNormal_finrank] at h
    omega
  have hker0:bank.ker≠⊥ := by intro h;rw [h,finrank_bot] at hker1;omega
  obtain ⟨mu,hmu,hmu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker0
  have hker:bank.ker=K∙mu:=by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmu)
    rw [finrank_span_singleton hmu0,hker1]
  have hz(i:I)(hi:i∈G)(X:L):(T.V i)*X.val*(T.U i)=0 := by
    have hN:= (mem_frobNormalBank_iff E X.val).mp X.property (Matrix.vecMulVec (a i) (a i)) (ha i hi)
    have hdot:dotProduct (a i) (X.val.mulVec (a i))=0 := by
      rw [frobToDual_apply] at hN
      simp only [dotProduct,Matrix.mulVec,Matrix.vecMulVec_apply,Finset.mul_sum]
      convert hN using 1
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp only [Matrix.vecMulVec_apply]
      ring
    rw [hU i hi,hV i hi,Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,hdot]
    simp
  have hNative(X:L)(p q:Fin 3):bank (fun j=>(T.V j.val*X.val*T.U j.val) p q)=if p=q then X else 0 := by
    apply Subtype.ext
    have he:=native_sandwich T hT X.val q p
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ\G:Finset I)) (fun i _ h=>by
      have hiG:i∈G:=by simpa using h
      rw [hz i hiG X,Matrix.zero_apply,zero_smul])] at he
    have hsub:(∑ i∈(Finset.univ\G:Finset I),(T.V i*X.val*T.U i) p q • T.W i)=
        ∑ j:J,(T.V j.val*X.val*T.U j.val) p q • T.W j.val :=
      Finset.sum_subtype (Finset.univ\G:Finset I) (fun _=>Iff.rfl) (fun i:I=>(T.V i*X.val*T.U i) p q • T.W i)
    rw [hsub] at he
    change ((∑ j:J,(T.V j.val*X.val*T.U j.val) p q • W' j : L):MatThree K)=(if p=q then X else 0 :L).val
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    change (∑ j:J,(T.V j.val*X.val*T.U j.val) p q • W j)=(if p=q then X else 0 :L).val
    by_cases hp:p=q
    · subst q;simpa [J,W] using he
    · simpa [J,W,hp,Ne.symm hp] using he
  exact hankel_native_one_relation_impossible bank hbank mu hmu0 hker (by omega) (fun j=>T.U j.val) (fun j=>T.V j.val) hNative

set_option pp.fullNames true
#print axioms native_hankel_zeroDefect16_impossible
end M3Integration
