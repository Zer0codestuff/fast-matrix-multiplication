import N17FullSiteRows
import N17UniqueNormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import N17NoRankOneFactor
import FullSplitTwoFull
import FrobNormalDimension
import N17InactiveFullCount
import SmallResponsePad
import NativeAnyLowResponse
import NativeConicN15
import AffineAllLowLiteral
import ConductorNormalDet
import FirstConductorIntegration

/-! BEGIN original N17HighMix.lean; exact body with imports hoisted. -/

/-! Three full first factors among the four inactive sites cannot
include at least two high response rows. Coordinate probes prove
literal independence and make the common-zero response impossible. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem three_native_response_rows_independent
    (L:Submodule K (MatThree K)) (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:L≃ₗ[K](Fin 4→K)) (j:Fin 3→Fin 4) (hj:Function.Injective j)
    (y:Fin 3→Fin 3→K)
    (w0 w1:Fin 2→K) (hw0:w0≠0) (hw1:w1≠0)
    (h0:∀ X,Matrix.vecMul (y 0) (P X)=tau X (j 0) • w0)
    (h1:∀ X,Matrix.vecMul (y 1) (P X)=tau X (j 1) • w1)
    (h2:∀ X, tau X (j 0)=0→tau X (j 1)=0→
      tau X (j 2)≠0→Matrix.vecMul (y 2) (P X)≠0) : LinearIndependent K y := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hes(X:L):∑ i:Fin 3,c i • Matrix.vecMul (y i) (P X)=0 := by
    have hh:=congrArg (fun z:Fin 3→K=>Matrix.vecMul z (P X)) hc
    change Matrix.vecMul (∑ i:Fin 3,c i • y i) (P X)=Matrix.vecMul 0 (P X) at hh
    rw [Matrix.sum_vecMul,Matrix.zero_vecMul] at hh
    simpa only [Matrix.smul_vecMul] using hh
  let X2:=tau.symm (Pi.single (j 2) 1)
  have h20:tau X2 (j 0)=0 := by
    have he:j 0≠j 2:=fun h=> (by decide:(0:Fin 3)≠2) (hj h)
    simp [X2,he]
  have h21:tau X2 (j 1)=0 := by
    have he:j 1≠j 2:=fun h=> (by decide:(1:Fin 3)≠2) (hj h)
    simp [X2,he]
  have h22:tau X2 (j 2)=1 := by simp [X2]
  have h2nz:=h2 X2 h20 h21 (by rw [h22];exact one_ne_zero)
  have hc2:c 2=0 := by
    have h:=hes X2
    rw [Fin.sum_univ_three,h0,h1,h20,h21,zero_smul,zero_smul,smul_zero,smul_zero,zero_add,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right h2nz
  let X0:=tau.symm (Pi.single (j 0) 1)
  have h00:tau X0 (j 0)=1 := by simp [X0]
  have h01:tau X0 (j 1)=0 := by
    have he:j 1≠j 0:=fun h=> (by decide:(1:Fin 3)≠0) (hj h)
    simp [X0,he]
  have hc0:c 0=0 := by
    have h:=hes X0
    rw [Fin.sum_univ_three,hc2,zero_smul,add_zero,h0,h1,h00,h01,one_smul,zero_smul,smul_zero,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hw0
  let X1:=tau.symm (Pi.single (j 1) 1)
  have h11:tau X1 (j 1)=1 := by simp [X1]
  have hc1:c 1=0 := by
    have h:=hes X1
    rw [Fin.sum_univ_three,hc0,hc2,zero_smul,zero_smul,zero_add,add_zero,h1,h11,one_smul] at h
    exact (smul_eq_zero.mp h).resolve_right hw1
  intro i
  fin_cases i <;> assumption

theorem independent_three_covectors_annihilator
    (y:Fin 3→Fin 3→K) (hy:LinearIndependent K y)
    (v:Fin 3→K) (hv:∀ j,dotProduct (y j) v=0) : v=0 := by
  have hspan:Submodule.span K (Set.range y)=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_span_eq_card hy,finrank_top,Module.finrank_fintype_fun_eq_card]
  let f:Module.Dual K (Fin 3→K):=dotLin v
  have he:Submodule.span K (Set.range y)≤f.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change dotProduct v (y j)=0
    rw [dotProduct_comm]
    exact hv j
  rw [hspan] at he
  funext p
  have hz:=LinearMap.mem_ker.mp (he (show Pi.single p 1∈(⊤:Submodule K (Fin 3→K)) from Submodule.mem_top))
  change dotProduct v (Pi.single p 1)=0 at hz
  rw [dotProduct_single_one] at hz
  exact hz

theorem matrix_two_independent_annihilator_rows
    (y:Fin 3→Fin 3→K) (hy:LinearIndependent K y)
    (Q:Matrix (Fin 3) (Fin 2) K)
    (h0:Matrix.vecMul (y 0) Q=0) (h1:Matrix.vecMul (y 1) Q=0) : Q.rank≤1 := by
  let Y:MatThree K:=Matrix.of y
  have hr:Y.rank=3 := by
    rw [←Matrix.finrank_span_range_row]
    change Module.finrank K (Submodule.span K (Set.range y))=3
    rw [finrank_span_eq_card hy,Fintype.card_fin]
  have hM:Y*Q=Matrix.vecMulVec (Pi.single 2 1) (fun q=>(Y*Q) 2 q) := by
    ext p q
    fin_cases p
    · have h:=congrFun h0 q
      simpa [Y,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply] using h
    · have h:=congrFun h1 q
      simpa [Y,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply] using h
    · simp [Matrix.vecMulVec_apply]
  have hh:(Y*Q).rank≤1 := by rw [hM];exact Matrix.rank_vecMulVec_le _ _
  have hs:=Matrix.rank_mul_ge Y Q
  rw [hr,Fintype.card_fin] at hs
  omega

theorem n17_twoHigh_oneLow_impossible
    (L:Submodule K (MatThree K)) (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:L≃ₗ[K](Fin 4→K)) (j:Fin 3→Fin 4) (hj:Function.Injective j)
    (y:Fin 3→Fin 3→K) (w0 w1 v:Fin 2→K) (hw0:w0≠0) (hw1:w1≠0)
    (h0:∀ X,Matrix.vecMul (y 0) (P X)=tau X (j 0) • w0)
    (h1:∀ X,Matrix.vecMul (y 1) (P X)=tau X (j 1) • w1)
    (h2:∀ X,dotProduct (Matrix.vecMul (y 2) (P X)) v=tau X (j 2))
    (U V:MatThree K) (hU:U.rank=3) (hV:V.rank=2)
    (hResp:∀ X,V*X.val*U=tau X (j 2) • (1:MatThree K)-P X*Matrix.vecMulVec v (y 2))
    (hRankOne:∀ X:L,X≠0→X.val.rank≤1→2≤(P X).rank) : False := by
  classical
  have hLI:=three_native_response_rows_independent L P tau j hj y w0 w1 hw0 hw1 h0 h1
    (fun X _ _ hX2 he=>hX2 (by have hh:=h2 X;rw [he,zero_dotProduct] at hh;exact hh.symm))
  have hex:∃ z:Fin 4,z∉Set.range j := by
    by_contra! h
    have hs:Function.Surjective j:=fun z=>h z
    have hc:=Fintype.card_le_of_surjective _ hs
    simp at hc
  obtain ⟨z,hz⟩:=hex
  let X:=tau.symm (Pi.single z 1)
  have ht(k:Fin 3):tau X (j k)=0:=by
    have he:j k≠z:=fun h=>hz ⟨k,h⟩
    simp [X,he]
  have hX0:X≠0 := by
    intro he
    have h:tau X z=1:=by simp [X]
    rw [he,map_zero,Pi.zero_apply] at h
    exact zero_ne_one h
  have hQ0:Matrix.vecMul (y 0) (P X)=0:=by rw [h0,ht,zero_smul]
  have hQ1:Matrix.vecMul (y 1) (P X)=0:=by rw [h1,ht,zero_smul]
  have hPv:(P X).mulVec v=0 := by
    apply independent_three_covectors_annihilator y hLI
    intro k
    have he:dotProduct (y k) ((P X).mulVec v)=dotProduct (Matrix.vecMul (y k) (P X)) v := by
      exact Matrix.dotProduct_mulVec _ _ _
    rw [he]
    fin_cases k
    · change dotProduct (Matrix.vecMul (y 0) (P X)) v=0;rw [hQ0,zero_dotProduct]
    · change dotProduct (Matrix.vecMul (y 1) (P X)) v=0;rw [hQ1,zero_dotProduct]
    · change dotProduct (Matrix.vecMul (y 2) (P X)) v=0;rw [h2,ht]
  have hmat:V*X.val*U=0:=by rw [hResp,ht,zero_smul,Matrix.mul_vecMulVec,hPv,Matrix.zero_vecMulVec,sub_zero]
  have h1r:=Matrix.rank_mul_ge V X.val
  have h2r:=Matrix.rank_mul_ge (V*X.val) U
  rw [hV,Fintype.card_fin] at h1r
  rw [hU,hmat,Matrix.rank_zero,Fintype.card_fin] at h2r
  have hXr:X.val.rank≤1:=by omega
  have hP2:=hRankOne X hX0 hXr
  have hP1:=matrix_two_independent_annihilator_rows y hLI (P X) hQ0 hQ1
  omega

set_option pp.fullNames true
#print axioms three_native_response_rows_independent
#print axioms independent_three_covectors_annihilator
#print axioms matrix_two_independent_annihilator_rows
#print axioms n17_twoHigh_oneLow_impossible
end M3Integration

/- END original N17HighMix.lean -/

/-! BEGIN original N17LowPairGeometry.lean; exact body with imports hoisted. -/


/-! The two low full-site compression spaces cannot coexist when
the four-dimensional normal bank has at most one projective rank-one
matrix. This module is independent of the particular response gauge. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K]

def evalPlaneMap (A:Matrix (Fin 3) (Fin 2) K) : MatThree K→ₗ[K]Matrix (Fin 3) (Fin 2) K :=
  { toFun := fun X=>X*A
    map_add' := fun X Y=>Matrix.add_mul _ _ _
    map_smul' := fun c X=>Matrix.smul_mul _ _ _ }

theorem compression_plane_rankOne
    (H:Submodule K (MatThree K)) (hH:3≤Module.finrank K H)
    (A:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2)
    (G:Submodule K (Fin 3→K)) (hG:Module.finrank K G=1)
    (hComp:∀ X∈H,X*A∈columnBank G) :
    ∃ X:MatThree K,X∈H ∧ X≠0 ∧ X*A=0 ∧ X.rank≤1 := by
  let f:H→ₗ[K]Matrix (Fin 3) (Fin 2) K:=(evalPlaneMap A).domRestrict H
  have hf:f.range≤columnBank G:=by rintro _ ⟨X,rfl⟩;exact hComp X.val X.property
  have hfr:=Submodule.finrank_mono hf
  rw [columnBank_finrank,hG,Fintype.card_fin] at hfr
  have hk:f.ker≠⊥:=by
    intro h
    have hinj:Function.Injective f := by
      intro x y he
      have hsub:f (x-y)=0:=(f.map_sub x y).trans (sub_eq_zero.mpr he)
      have hh:x-y∈f.ker:=hsub
      rw [h,Submodule.mem_bot] at hh
      exact sub_eq_zero.mp hh
    have hdim:Module.finrank K f.range=Module.finrank K H:=LinearMap.finrank_range_of_inj hinj
    change Module.finrank K f.range≤1*2 at hfr
    omega
  obtain ⟨X,hX,hX0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hXA:X.val*A=0:=hX
  have hR:=Matrix.rank_mul_ge X.val A
  rw [hXA,Matrix.rank_zero,hA,Fintype.card_fin] at hR
  exact ⟨X.val,X.property,fun he=>hX0 (Subtype.ext he),hXA,by omega⟩

theorem plane_mul_zero_kernel
    (X:MatThree K) (hX:X≠0) (hR:X.rank≤1)
    (A:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2) (hXA:X*A=0) :
    A.mulVecLin.range=X.mulVecLin.ker := by
  have hle:A.mulVecLin.range≤X.mulVecLin.ker := by
    rintro z ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change X.mulVec (A.mulVec v)=0
    rw [Matrix.mulVec_mulVec,hXA,Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_le hle
  have hr:X.rank≠0:=by
    intro he
    have hh:Module.finrank K X.mulVecLin.range=0:=by rw [Matrix.finrank_range_mulVecLin,he]
    have hz:X.mulVecLin=0:=LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hh)
    exact hX (Matrix.mulVecLin_injective (by simpa using hz))
  have hk:=X.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
  rw [Matrix.finrank_range_mulVecLin,hA]
  omega

theorem compression_same_plane_union
    (A B:Matrix (Fin 3) (Fin 2) K)
    (hAB:A.mulVecLin.range=B.mulVecLin.range)
    (G:Submodule K (Fin 3→K)) (X:MatThree K)
    (hXA:X*A∈columnBank G) : X*B∈columnBank G := by
  intro q
  let y:Fin 3→K:=fun p=>B p q
  have hy:y∈B.mulVecLin.range := ⟨Pi.single q 1,by
    funext p
    change dotProduct (fun j=>B p j) (Pi.single q 1)=B p q
    exact dotProduct_single_one _ _⟩
  rw [←hAB] at hy
  obtain ⟨c,hc⟩:=hy
  have he:(fun p=>(X*B) p q)=(X*A).mulVec c := by
    change X.mulVec y=(X*A).mulVec c
    rw [←hc]
    change X.mulVec (A.mulVec c)=(X*A).mulVec c
    rw [Matrix.mulVec_mulVec]
  rw [he]
  have hsum:(X*A).mulVec c=∑ j:Fin 2,c j • (fun p=>(X*A) p j) := by
    funext p
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hsum]
  exact G.sum_mem (fun j _=>G.smul_mem _ (hXA j))

set_option pp.fullNames true
#print axioms compression_plane_rankOne
#print axioms plane_mul_zero_kernel
#print axioms compression_same_plane_union
end M3Integration

/- END original N17LowPairGeometry.lean -/

/-! BEGIN original N17LowPairTerminal.lean; exact body with imports hoisted. -/

/-! Exact dimensions for the preceding two-plane compression
terminal. One full low-site compression always produces a rank-one
normal; two force a projective line of them. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K]

theorem evalPlaneMap_surjective (A:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2) :
    Function.Surjective (evalPlaneMap A) := by
  have hk:A.mulVecLin.ker=⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have h:=A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,hA,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  obtain ⟨B,hB⟩:=A.mulVecLin.exists_leftInverse_of_injective hk
  let M:=B.toMatrix'
  have hM:M*A=1 := by
    have hh:=congrArg LinearMap.toMatrix' hB
    rw [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,LinearMap.toMatrix'_id] at hh
    exact hh
  intro X
  refine ⟨X*M,?_⟩
  change X*M*A=X
  rw [Matrix.mul_assoc,hM,Matrix.mul_one]

theorem evalPlaneMap_ker_dim (A:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2) :
    Module.finrank K (evalPlaneMap A).ker=3 := by
  have h:=(evalPlaneMap A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (evalPlaneMap_surjective A hA),finrank_top] at h
  simp only [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at h
  omega

theorem compression_planeSpace_finrank_le
    (A:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2)
    (G:Submodule K (Fin 3→K)) (hG:Module.finrank K G=1) :
    Module.finrank K ((columnBank (Q:=Fin 2) G).comap (evalPlaneMap A))≤5 := by
  let C:Submodule K (MatThree K):=(columnBank G).comap (evalPlaneMap A)
  let f:C→ₗ[K]Matrix (Fin 3) (Fin 2) K:=(evalPlaneMap A).domRestrict C
  have hr:f.range≤columnBank G:=by
    rintro _ ⟨X,rfl⟩
    exact X.property
  have hfr:=Submodule.finrank_mono hr
  rw [columnBank_finrank,hG,Fintype.card_fin] at hfr
  let g:f.ker→ₗ[K](evalPlaneMap A).ker:=
    { toFun := fun x=>⟨x.val.val,x.property⟩
      map_add' := fun x y=>Subtype.ext rfl
      map_smul' := fun c x=>Subtype.ext rfl }
  have hgi:Function.Injective g := fun x y he=>Subtype.ext (Subtype.ext (congrArg (fun z:(evalPlaneMap A).ker=>z.val) he))
  have hg:=LinearMap.finrank_le_finrank_of_injective hgi
  rw [evalPlaneMap_ker_dim A hA] at hg
  have hd:Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K C:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K C≤5
  omega

theorem rankOne_bank_dim_le_one
    (L M:Submodule K (MatThree K)) (hML:M≤L) (hM:∀ X∈M,X.rank≤1)
    (hUnique:∀ X Y:MatThree K,X∈L→Y∈L→X≠0→Y≠0→X.rank≤1→Y.rank≤1→X∈K∙Y) :
    Module.finrank K M≤1 := by
  by_cases h:M=⊥
  · rw [h,finrank_bot];omega
  obtain ⟨Y,hY,hY0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  have hm:M≤K∙Y := by
    intro X hX
    by_cases hz:X=0
    · rw [hz];exact Submodule.zero_mem _
    exact hUnique X Y (hML hX) (hML hY) hz hY0 (hM X hX) (hM Y hY)
  have he:=Submodule.finrank_mono hm
  rw [finrank_span_singleton hY0] at he
  exact he

theorem two_compression_low_sites_impossible
    (L H0 H1:Submodule K (MatThree K))
    (hL:Module.finrank K L=4) (h0:H0≤L) (h1:H1≤L)
    (hd0:Module.finrank K H0=3) (hd1:Module.finrank K H1=3) (hne:H0≠H1)
    (A B:Matrix (Fin 3) (Fin 2) K) (hA:A.rank=2) (hB:B.rank=2)
    (G0 G1:Submodule K (Fin 3→K)) (hg0:Module.finrank K G0=1) (hg1:Module.finrank K G1=1)
    (hC0:∀ X∈H0,X*A∈columnBank G0) (hC1:∀ X∈H1,X*B∈columnBank G1)
    (hUnique:∀ X Y:MatThree K,X∈L→Y∈L→X≠0→Y≠0→X.rank≤1→Y.rank≤1→X∈K∙Y) : False := by
  classical
  obtain ⟨X,hX,hX0,hXA,hXR⟩:=compression_plane_rankOne H0 (by omega) A hA G0 hg0 hC0
  obtain ⟨Y,hY,hY0,hYB,hYR⟩:=compression_plane_rankOne H1 (by omega) B hB G1 hg1 hC1
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hUnique X Y (h0 hX) (h1 hY) hX0 hY0 hXR hYR)
  have hc0:c≠0:=by intro he;rw [he,zero_smul] at hc;exact hX0 hc.symm
  have hXB:X*B=0 := by rw [←hc,Matrix.smul_mul,hYB,smul_zero]
  have hAB:A.mulVecLin.range=B.mulVecLin.range :=
    (plane_mul_zero_kernel X hX0 hXR A hA hXA).trans (plane_mul_zero_kernel X hX0 hXR B hB hXB).symm
  have hC1':∀ Z∈H1,Z*A∈columnBank G1:=fun Z hZ=>compression_same_plane_union B A hAB.symm G1 Z (hC1 Z hZ)
  have hs:H0⊔H1=L := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le h0 h1)
    rw [hL]
    by_contra! h
    have hh:H0⊔H1=H0 := by
      symm
      exact Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have hle:H1≤H0:=hh ▸ le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  have hInf:=Submodule.finrank_sup_add_finrank_inf_eq H0 H1
  rw [hs,hL,hd0,hd1] at hInf
  by_cases hG:G0=G1
  · let C:Submodule K (MatThree K):=(columnBank (Q:=Fin 2) G0).comap (evalPlaneMap A)
    have hLC:L≤C := by
      rw [←hs]
      apply sup_le
      · exact hC0
      · intro z hz
        change z*A∈columnBank G0
        rw [hG];exact hC1' z hz
    let R:Submodule K (MatThree K):=columnBank G0
    have hRC:R≤C := by
      intro Z hZ
      change Z*A∈columnBank G0
      intro q
      have hh:(fun p=>(Z*A) p q)=∑ j:Fin 3,A j q • (fun p=>Z p j) := by
        funext p;simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
      rw [hh]
      exact G0.sum_mem (fun j _=>G0.smul_mem _ (hZ j))
    have hD:Module.finrank K C≤5:=compression_planeSpace_finrank_le A hA G0 hg0
    have hR:Module.finrank K R=3 := by rw [show R=columnBank G0 from rfl,columnBank_finrank,hg0,Fintype.card_fin]
    have hsup:=Submodule.finrank_mono (sup_le hLC hRC : L⊔R≤C)
    have hd:=Submodule.finrank_sup_add_finrank_inf_eq L R
    rw [hL,hR] at hd
    have hRank(Z:MatThree K)(hZ:Z∈L⊓R):Z.rank≤1 := by
      rw [←Matrix.finrank_span_range_col]
      have hle:Submodule.span K (Set.range Z.col)≤G0:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hZ.2 j)
      exact (Submodule.finrank_mono hle).trans (by omega)
    have hu:=rankOne_bank_dim_le_one L (L⊓R) inf_le_left hRank hUnique
    omega
  · have hi:(G0⊓G1)=⊥ := by
      by_contra hn
      obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
      have h0v:K∙v=G0 := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv.1) (by rw [finrank_span_singleton hv0,hg0])
      have h1v:K∙v=G1 := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv.2) (by rw [finrank_span_singleton hv0,hg1])
      exact hG (h0v.symm.trans h1v)
    have hRank(Z:MatThree K)(hZ:Z∈H0⊓H1):Z.rank≤1 := by
      have hZA:Z*A=0 := by
        ext p q
        have hmem:(fun r=>(Z*A) r q)∈G0⊓G1:=⟨hC0 Z hZ.1 q,hC1' Z hZ.2 q⟩
        rw [hi,Submodule.mem_bot] at hmem
        exact congrFun hmem p
      have hh:=Matrix.rank_mul_ge Z A
      rw [hZA,Matrix.rank_zero,hA,Fintype.card_fin] at hh
      omega
    have hu:=rankOne_bank_dim_le_one L (H0⊓H1) (inf_le_left.trans h0) hRank hUnique
    omega

set_option pp.fullNames true
#print axioms evalPlaneMap_surjective
#print axioms evalPlaneMap_ker_dim
#print axioms compression_planeSpace_finrank_le
#print axioms rankOne_bank_dim_le_one
#print axioms two_compression_low_sites_impossible
end M3Integration

/- END original N17LowPairTerminal.lean -/

/-! BEGIN original N17LowSiteNative.lean; exact body with imports hoisted. -/

/-! A physical full-U low-response site induces exactly the
two-plane compression used by the independent rank-one uniqueness
terminal. The coefficient hyperplanes are genuine subspaces of L. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem low_full_site_compression
    (L:Submodule K (MatThree K)) (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:Module.Dual K L) (v:Fin 2→K) (y:Fin 3→K) (hy:y≠0)
    (U V:MatThree K) (hU:U.rank=3) (hV:V.rank=2)
    (hResp:∀ X,V*X.val*U=tau X • (1:MatThree K)-P X*Matrix.vecMulVec v y) :
    ∃ (A:Matrix (Fin 3) (Fin 2) K) (G:Submodule K (Fin 3→K)),
      A.rank=2 ∧ Module.finrank K G=1 ∧
      ∀ X∈tau.ker.map L.subtype,X*A∈columnBank G := by
  let Y:Submodule K (Fin 3→K):=(dotLin y).ker
  have hY:Module.finrank K Y=2:=by
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hy
    have hs:Function.Surjective (dotLin y):=by
      intro v
      refine ⟨Pi.single j (v/y j),?_⟩
      change dotProduct y (Pi.single j (v/y j))=v
      rw [dotProduct_single]
      field_simp [hj]
    have hh:=(dotLin y).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change 1+Module.finrank K Y=3 at hh
    omega
  let B:=Module.finBasisOfFinrankEq K Y hY
  let Q:Matrix (Fin 3) (Fin 2) K:=fun p j=>(B j).val p
  have hQ:Q.rank=2 := by
    rw [←Matrix.finrank_span_range_col]
    have hLI:LinearIndependent K (fun j:Fin 2=>(B j).val):=
      B.linearIndependent.map' Y.subtype (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
    change Module.finrank K (Submodule.span K (Set.range fun j:Fin 2=>(B j).val))=2
    rw [finrank_span_eq_card hLI,Fintype.card_fin]
  let A:=U*Q
  let G:Submodule K (Fin 3→K):=V.mulVecLin.ker
  have hA:A.rank=2 := by
    have hh:=Matrix.rank_mul_ge U Q
    rw [hU,hQ,Fintype.card_fin] at hh
    have he:=Matrix.rank_mul_le_right U Q
    rw [hQ] at he
    change 3+2≤A.rank+3 at hh
    change A.rank≤2 at he
    omega
  have hG:Module.finrank K G=1 := by
    have hh:=V.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,hV,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change 2+Module.finrank K G=3 at hh
    omega
  refine ⟨A,G,hA,hG,?_⟩
  rintro X ⟨Z,hZ,rfl⟩
  have hz:tau Z=0:=hZ
  have hYQ:Matrix.vecMul y Q=0 := by
    funext q
    have hh:dotProduct y (B q).val=0:=(B q).property
    exact hh
  have he:V*Z.val*A=0 := by
    change V*Z.val*(U*Q)=0
    rw [←Matrix.mul_assoc,hResp,hz,zero_smul,zero_sub,Matrix.neg_mul,Matrix.mul_assoc,Matrix.vecMulVec_mul,hYQ,Matrix.vecMulVec_zero,Matrix.mul_zero,neg_zero]
  intro q
  apply LinearMap.mem_ker.mpr
  funext p
  have hh:=congrFun (congrFun he p) q
  change V.mulVec (fun r=>(Z.val*A) r q) p=0
  rw [Matrix.mul_assoc] at hh
  exact hh

theorem coordinate_hyperplane_dim
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (coord:L≃ₗ[K](Fin 4→K)) (j:Fin 4) :
    Module.finrank K (((LinearMap.proj j).comp coord.toLinearMap).ker.map L.subtype)=3 := by
  let tau:Module.Dual K L:=(LinearMap.proj j).comp coord.toLinearMap
  have ht:Function.Surjective tau:=fun x=>⟨coord.symm (Pi.single j x),by simp [tau]⟩
  have h:=tau.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top,Module.finrank_self,hL] at h
  change Module.finrank K (tau.ker.map L.subtype)=3
  rw [←(Submodule.equivMapOfInjective L.subtype L.subtype_injective tau.ker).finrank_eq]
  omega

theorem coordinate_hyperplane_distinct
    (L:Submodule K (MatThree K))
    (coord:L≃ₗ[K](Fin 4→K)) (i j:Fin 4) (hne:i≠j) :
    ((LinearMap.proj i).comp coord.toLinearMap).ker.map L.subtype≠
      ((LinearMap.proj j).comp coord.toLinearMap).ker.map L.subtype := by
  intro he
  let X:=coord.symm (Pi.single j 1)
  have hXi:coord X i=0:=by simp [X,Pi.single_eq_of_ne hne]
  have hXj:coord X j=1:=by simp [X]
  have hmem:X.val∈((LinearMap.proj i).comp coord.toLinearMap).ker.map L.subtype :=
    ⟨X,hXi,rfl⟩
  rw [he] at hmem
  obtain ⟨Y,hY,hXY⟩:=hmem
  have hh:Y=X:=L.subtype_injective hXY
  subst Y
  have h0:coord X j=0:=hY
  exact one_ne_zero (hXj.symm.trans h0)

set_option pp.fullNames true
#print axioms low_full_site_compression
#print axioms coordinate_hyperplane_dim
#print axioms coordinate_hyperplane_distinct
end M3Integration

/- END original N17LowSiteNative.lean -/

/-! BEGIN original N17ResponseTerminal.lean; exact body with imports hoisted. -/




/-! Final physical n17 response case split. This conditional
terminal assumes only the exact response formula and three literal
full-U inactive sites; all geometric and coordinate lemmas are
proved in the preceding modules. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem n17_three_high_impossible
    (L:Submodule K (MatThree K)) (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (coord:L≃ₗ[K](Fin 4→K)) (j:Fin 3→Fin 4) (hj:Function.Injective j)
    (y:Fin 3→Fin 3→K) (w:Fin 3→Fin 2→K) (hw:∀ k,w k≠0)
    (hrow:∀ k X,Matrix.vecMul (y k) (P X)=coord X (j k) • w k)
    (U V:Fin 4→MatThree K) (ell:Fin 4→Matrix (Fin 2) (Fin 3) K)
    (hNoFull:∀ k,(U k).det=0∨(V k).det=0)
    (hResp:∀ k X,V k*X.val*U k=coord X k • (1:MatThree K)-P X*ell k) : False := by
  have hLI:=three_native_response_rows_independent L P coord j hj y (w 0) (w 1)
    (hw 0) (hw 1) (hrow 0) (hrow 1) (fun X _ _ h2=>by rw [hrow];exact smul_ne_zero h2 (hw 2))
  have hex:∃ z:Fin 4,z∉Set.range j := by
    by_contra! h
    have hc:=Fintype.card_le_of_surjective j (fun z=>h z)
    simp at hc
  obtain ⟨z,hz⟩:=hex
  let X:=coord.symm (Pi.single z 1)
  have ht(k:Fin 3):coord X (j k)=0:=by
    have he:j k≠z:=fun h=>hz ⟨k,h⟩
    simp [X,he]
  have hP:P X=0 := by
    ext p q
    have hzero:(fun p=>P X p q)=0:=independent_three_covectors_annihilator y hLI _
      (fun k=>by
        have h:=congrFun (hrow k X) q
        simpa [ht,Matrix.vecMul,dotProduct] using h)
    exact congrFun hzero p
  have h:=hResp z X
  have hz1:coord X z=1:=by simp [X]
  rw [hP,Matrix.zero_mul,sub_zero,hz1,one_smul] at h
  have hh:=congrArg Matrix.det h
  rcases hNoFull z with hu|hv
  · simp [Matrix.det_mul,hu] at hh
  · simp [Matrix.det_mul,hv] at hh

theorem n17_three_full_response_impossible
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (coord:L≃ₗ[K](Fin 4→K)) (ell:Fin 4→Matrix (Fin 2) (Fin 3) K)
    (U V:Fin 4→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=coord X j • (1:MatThree K)-P X*ell j)
    (j:Fin 3→Fin 4) (hj:Function.Injective j) (hU:∀ k,(U (j k)).rank=3) : False := by
  let tau(k:Fin 4):Module.Dual K L:=(LinearMap.proj k).comp coord.toLinearMap
  have hsep:∀ X:L,X≠0→∃ k,tau k X≠0:=by
    intro X hX
    have he:coord X≠0:=fun h=>hX (coord.injective (h.trans (map_zero coord).symm))
    exact M3Pointcap.exists_nonzero_coord he
  have hNo:=n17_no_joint_full_response L hL P tau hsep ell U V hResp
  have hNoRank(k:Fin 4):2≤(U k).rank ∧ 2≤(V k).rank:=
    n17_no_rankOne_factor L hL P coord ell U V hResp hNo k
  have hV(k:Fin 3):(V (j k)).rank=2 := by
    have hdet: (V (j k)).det=0:=(hNo (j k)).resolve_left (full_rank_three_det_ne_zero _ (hU k))
    have hr:=Matrix.rank_le_card_width (V (j k))
    rw [Fintype.card_fin] at hr
    have hne:(V (j k)).rank≠3:=fun he=>full_rank_three_det_ne_zero _ he hdet
    have hlow:2≤(V (j k)).rank:=(hNoRank (j k)).2
    omega
  choose y hy0 hy using (fun k:Fin 3=>matrix_rank_two_left_null (V (j k)) (hV k))
  let X0(k:Fin 3):L:=coord.symm (Pi.single (j k) 1)
  have h01(k:Fin 3):tau (j k) (X0 k)=1:=by simp [tau,X0]
  have hHigh(k:Fin 3)(hk:(ell (j k)).rank=2):∃ w:Fin 2→K,w≠0 ∧
      ∀ X,Matrix.vecMul (y k) (P X)=coord X (j k) • w := by
    obtain ⟨w,hw,_,h⟩:=n17_high_response_row P (tau (j k)) (ell (j k)) (U (j k)) (V (j k))
      (hResp (j k)) (y k) (hy0 k) (hy k) (X0 k) (h01 k) hk
    exact ⟨w,hw,h⟩
  have hLow(k:Fin 3)(hk:(ell (j k)).rank≠2):∃ v:Fin 2→K,v≠0 ∧
      ell (j k)=Matrix.vecMulVec v (y k) ∧
      ∀ X,dotProduct (Matrix.vecMul (y k) (P X)) v=coord X (j k) := by
    have he:=Matrix.rank_le_card_height (ell (j k))
    rw [Fintype.card_fin] at he
    exact n17_low_response_row P (tau (j k)) (ell (j k)) (U (j k)) (V (j k))
      (hResp (j k)) (y k) (hy0 k) (hy k) (X0 k) (h01 k) (by omega)
  have hUnique:∀ X Y:MatThree K,X∈L→Y∈L→X≠0→Y≠0→X.rank≤1→Y.rank≤1→X∈K∙Y := by
    intro X Y hX hY hx0 hy0 hx hy
    let x:L:=⟨X,hX⟩
    let z:L:=⟨Y,hY⟩
    have hz0:z≠0:=fun he=>hy0 (congrArg Subtype.val he)
    have hx0':x≠0:=fun he=>hx0 (congrArg Subtype.val he)
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (n17_unique_rankone_normal L P coord ell U V hResp z x hz0 hx0' hy hx)
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  have hRankOne:∀ X:L,X≠0→X.val.rank≤1→2≤(P X).rank:=fun X hX hR=>
    le_of_eq (n17_rankone_high_row_identity L P coord ell U V hResp X hX hR).1.symm
  have twoLow(k l:Fin 3)(hne:k≠l)(hk:(ell (j k)).rank≠2)(hl:(ell (j l)).rank≠2):False := by
    obtain ⟨v,_,he,_⟩:=hLow k hk
    obtain ⟨w,_,hf,_⟩:=hLow l hl
    have hRk:=hResp (j k)
    have hRl:=hResp (j l)
    rw [he] at hRk
    rw [hf] at hRl
    obtain ⟨A,G,hA,hG,hC⟩:=low_full_site_compression L P (tau (j k)) v (y k) (hy0 k) (U (j k)) (V (j k)) (hU k) (hV k) hRk
    obtain ⟨B,H,hB,hH,hD⟩:=low_full_site_compression L P (tau (j l)) w (y l) (hy0 l) (U (j l)) (V (j l)) (hU l) (hV l) hRl
    exact two_compression_low_sites_impossible L ((tau (j k)).ker.map L.subtype) ((tau (j l)).ker.map L.subtype) hL
      (by rintro _ ⟨X,_,rfl⟩;exact X.property) (by rintro _ ⟨X,_,rfl⟩;exact X.property)
      (coordinate_hyperplane_dim L hL coord (j k)) (coordinate_hyperplane_dim L hL coord (j l))
      (coordinate_hyperplane_distinct L coord (j k) (j l) (fun hh=>hne (hj hh)))
      A B hA hB G H hG hH hC hD hUnique
  have twoHighOneLow (e:Fin 3≃Fin 3)
      (h0:(ell (j (e 0))).rank=2) (h1:(ell (j (e 1))).rank=2) (h2:(ell (j (e 2))).rank≠2) : False := by
    obtain ⟨w0,hw0,hrow0⟩:=hHigh (e 0) h0
    obtain ⟨w1,hw1,hrow1⟩:=hHigh (e 1) h1
    obtain ⟨v,_,he,hrow2⟩:=hLow (e 2) h2
    have hh:=hResp (j (e 2))
    rw [he] at hh
    exact n17_twoHigh_oneLow_impossible L P coord (j ∘ e) (hj.comp e.injective) (y ∘ e)
      w0 w1 v hw0 hw1 hrow0 hrow1 hrow2 (U (j (e 2))) (V (j (e 2))) (hU (e 2)) (hV (e 2)) hh hRankOne
  by_cases h0:(ell (j 0)).rank=2
  · by_cases h1:(ell (j 1)).rank=2
    · by_cases h2:(ell (j 2)).rank=2
      · have hall(k:Fin 3):(ell (j k)).rank=2:=by fin_cases k <;> assumption
        choose w hw hrow using fun k=>hHigh k (hall k)
        exact n17_three_high_impossible L P coord j hj y w hw hrow U V ell hNo hResp
      · exact twoHighOneLow (Equiv.refl _) h0 h1 h2
    · by_cases h2:(ell (j 2)).rank=2
      · exact twoHighOneLow (Equiv.swap 1 2) (by change (ell (j 0)).rank=2;exact h0) (by change (ell (j 2)).rank=2;exact h2) (by change (ell (j 1)).rank≠2;exact h1)
      · exact twoLow 1 2 (by decide) h1 h2
  · by_cases h1:(ell (j 1)).rank=2
    · by_cases h2:(ell (j 2)).rank=2
      · exact twoHighOneLow (Equiv.swap 0 2) (by change (ell (j 2)).rank=2;exact h2) (by change (ell (j 1)).rank=2;exact h1) (by change (ell (j 0)).rank≠2;exact h0)
      · exact twoLow 0 2 (by decide) h0 h2
    · exact twoLow 0 1 (by decide) h0 h1

set_option pp.fullNames true
#print axioms n17_three_high_impossible
#print axioms n17_three_full_response_impossible
end M3Integration

/- END original N17ResponseTerminal.lean -/

/-! BEGIN original NativeAllLowN17.lean; exact body with imports hoisted. -/





/-! Universal all-low E5 active-count17 native closure. This uses
only E dimension and the literal low support, not any conic chart. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem native_allLow17_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (G:Finset I) (hG:G.card=17) (hE:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) : False := by
  let Cb:=Module.finBasisOfFinrankEq K E he
  let C:Fin 5→MatThree K:=fun j=>(Cb j).val
  have hCm:∀ j,C j∈E:=fun j=>(Cb j).property
  have hCI:LinearIndependent K C:=Cb.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  let J:={i // i∈(Finset.univ\G : Finset I)}
  let L:=transposeE (frobNormalBank E)
  have hL:Module.finrank K L=4 := by have h:=physicalNormalBank_finrank E;change Module.finrank K L+Module.finrank K E=9 at h;omega
  have hJ:Fintype.card J=4:=by rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ G),Finset.card_univ,hi,hG]
  let e:J≃Fin 4:=Fintype.equivFinOfCardEq hJ
  let W:J→MatThree K:=fun j=>T.W j.val
  have hspan:Submodule.span K (Set.range W)=L:=low_support_inactive_normal_span T hT E he G (by omega) hE a b hU
  have hW:∀ i∉G,T.W i∈L := by
    intro i hiG
    let j:J:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩⟩
    rw [←hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  let bank:(J→K)→ₗ[K]L:=bankMap (fun j=> (⟨W j,hW j.val (Finset.mem_sdiff.mp j.property).2⟩:L))
  have hs:Function.Surjective bank:=bankMap_subtype_surjective L W _ hspan
  have hdim:Module.finrank K (J→K)=Module.finrank K L:=by rw [Module.finrank_fintype_fun_eq_card,hJ,hL]
  have hinj:Function.Injective bank:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  let coord:L≃ₗ[K](J→K):=(LinearEquiv.ofBijective bank ⟨hinj,hs⟩).symm
  have hcoord:∀ v,(coord.symm v).val=∑ i:J,v i • T.W i.val := by
    intro v
    change ((∑ j:J,v j • (⟨W j,hW j.val (Finset.mem_sdiff.mp j.property).2⟩:L):L):MatThree K)=_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rfl
  let R:=activeResponseSpace T G a L
  let d:=Module.finrank K R
  let B:=Module.finBasisOfFinrankEq K R (rfl:Module.finrank K R=d)
  have hd:d≤2 := by
    have h:=native_activeResponseSpace_dimension T hT E G hE a b hU C hCm hCI
    change d+15≤G.card at h
    omega
  obtain ⟨ell,hresp⟩:=inactive_basis_native_response T hT G a b hU L hW B coord hcoord
  let P:=activeResponseMatrix T G a L B
  let P':=padResponseLin hd P
  let ell':Fin 4→Matrix (Fin 2) (Fin 3) K:=fun j=>responsePadMatrix hd*ell (e.symm j)
  let coord':L≃ₗ[K](Fin 4→K):=coord.trans (LinearEquiv.piCongrLeft' K (fun _:J=>K) e)
  let U':Fin 4→MatThree K:=fun j=>T.U (e.symm j).val
  let V':Fin 4→MatThree K:=fun j=>T.V (e.symm j).val
  have hResp(j:Fin 4)(X:L):V' j*X.val*U' j=coord' X j • (1:MatThree K)-P' X*ell' j := by
    change T.V (e.symm j).val*X.val*T.U (e.symm j).val=coord X (e.symm j) • (1:MatThree K)-
      padResponseLin hd P X*(responsePadMatrix hd*ell (e.symm j))
    rw [paddedResponse_product]
    exact hresp _ _
  have hLow(i:I)(hi:i∈G):(T.U i).rank≤1:=by rw [hU i hi];exact Matrix.rank_vecMulVec_le _ _
  have hFull:=n17_three_full_inactive T hT hi G hG hLow
  let F:=Gᶜ.filter (fun i=>(T.U i).rank=3)
  obtain ⟨S,hS,hS3⟩:=Finset.exists_subset_card_eq hFull
  let z:{i // i∈S}≃Fin 3:=Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hS3])
  let j:Fin 3→Fin 4:=fun k=>e ⟨(z.symm k).val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    Finset.mem_compl.mp (Finset.mem_filter.mp (hS (z.symm k).property)).1⟩⟩
  have hj:Function.Injective j := by
    intro k l he
    apply z.symm.injective
    apply Subtype.ext
    exact congrArg (fun x:J=>x.val) (e.injective he)
  have hUf(k:Fin 3):(U' (j k)).rank=3 := by
    change (T.U (e.symm (e ⟨(z.symm k).val,_⟩)).val).rank=3
    rw [e.symm_apply_apply]
    exact (Finset.mem_filter.mp (hS (z.symm k).property)).2
  exact n17_three_full_response_impossible L hL P' coord' ell' U' V' hResp j hj hUf

set_option pp.fullNames true
#print axioms native_allLow17_impossible
end M3Integration

/- END original NativeAllLowN17.lean -/

/-! BEGIN original NativeConicN17.lean; exact body with imports hoisted. -/





/-! Exact fixed all-low E5 active-count17 closure. No assumption
about the shape of the fixed conic's second physical row fibres.
The only fixed conic data used is the five native polynomial words. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem native_fixed_allLow_conic17_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (G:Finset I) (hG:G.card=17) (hE:supported T G E)
    (a b:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) : False := by
  exact native_allLow17_impossible T hT hi E he G hG hE a b hU

set_option pp.fullNames true
#print axioms native_fixed_allLow_conic17_impossible
end M3Integration

/- END original NativeConicN17.lean -/

/-! BEGIN original ZeroStationFixedN17.lean; exact body with imports hoisted. -/





/-! Native t0,d3,e5 all-low active-count17 terminal. All chart data,
normal guard, physical test support and literal rankone factors are
derived from the conductor. The generic hmeet connector remains
explicit until the common first-conductor theorem is imported. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem no_zeroStation_allLow_count17
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta) (hne:∀ i,(T.U i).mulVec eta≠0)
    (hgenZero:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p)
    (hcount:(Finset.univ.filter (fun i=>conductorCoordinates T eta hd i≠0)).card=17) : False := by
  let hm:=exact_length21_minimal hT (by decide) (by decide) (by decide) hi.le
  have hpoint:=strong_pointCapacity hT (by decide) (by decide) (by decide) hi.le
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let d:=conductorCoordinates T eta hd
  let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (d i))).card
  have hn8:8≤n:=allLow_zeroStation_group_ge_eight hm (by decide) hpoint eta heta u0 hn hgen hne hM hd he hpt hmeet hnone hLow
  obtain ⟨hz,hspan⟩:=actual_zeroStation_dyad_data hm (by decide) eta heta u0 hn hM hd he hpt hmeet hnone
  obtain ⟨A,B,t,g,w,ht,hact,hdyad⟩:=affine_group_data_of_many a d hz hspan (by omega:7≤n)
  obtain ⟨hactive,b,hU⟩:=affine_allLow_literal_coefficients T eta d hne hLow g w t A B hdyad
  obtain ⟨hE5,hE,C,hCm,hC⟩:=affine_conductor_native_words T hT eta hd he g w t A B hdyad
  have heq:activeConicSupport w=Finset.univ.filter (fun i=>d i≠0) := by
    ext i
    simp [activeConicSupport,hactive]
  have hs:(activeConicSupport w).card=17 := by rw [heq];exact hcount
  have hCI:=conic_native_coefficients_independent T g w t ht (by omega) hact C hC
  exact native_fixed_allLow_conic17_impossible T hT hi (T.physicalE eta) hE5 (activeConicSupport w) hs hE
    (fun i=>A (affineQuad (t (g i)))) b g w t
    (fun i hi=>hU i ((Finset.mem_filter.mp hi).2)) C hC hCm hCI

theorem actual_no_zeroStation_allLow_count17
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta)
    (hgenZero:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0)
    (hd:Module.finrank K (T.conductorD eta)=3) (he:Module.finrank K (T.conductorE eta)=5)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p)
    (hcount:(Finset.univ.filter (fun i=>conductorCoordinates T eta hd i≠0)).card=17) : False := by
  obtain ⟨hne,hM,hpt,hmeet⟩:=actual_zeroStation_base_guards hm hi eta u0 heta hn hdir hcol hray
  exact no_zeroStation_allLow_count17 T hm.1 hi eta u0 heta hn hdir hne hgenZero hM hd he hpt hmeet hnone hLow hcount

set_option pp.fullNames true
#print axioms no_zeroStation_allLow_count17
#print axioms actual_no_zeroStation_allLow_count17
end M3Integration

/- END original ZeroStationFixedN17.lean -/
