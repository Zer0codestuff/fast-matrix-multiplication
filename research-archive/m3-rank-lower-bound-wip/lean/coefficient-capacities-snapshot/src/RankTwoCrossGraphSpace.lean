import RankTwoAlternatingGraph
/-! Elementary full-cross classification of a singular matrix space
containing diag(1,1,0). The isotropic cross image is at most two
-dimensional, so a full upper cross determines the lower cross. -/
namespace M3Native
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K] [Infinite K]

def rankTwoB : Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K) where
  toFun M:=![M 0 2,M 1 2]
  map_add' X Y:=by funext j;fin_cases j <;>rfl
  map_smul' c X:=by funext j;fin_cases j <;>rfl

def rankTwoC : Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K) where
  toFun M:=![M 2 0,M 2 1]
  map_add' X Y:=by funext j;fin_cases j <;>rfl
  map_smul' c X:=by funext j;fin_cases j <;>rfl

def rankTwoTopCross : (Fin 4→K)→ₗ[K](Fin 2→K) where
  toFun z:=![z 0,z 1]
  map_add' x y:=by funext j;fin_cases j <;>rfl
  map_smul' c x:=by funext j;fin_cases j <;>rfl

theorem rankTwoTopCross_apply (M:Matrix (Fin 3) (Fin 3) K):
    rankTwoTopCross (rankTwoCrossLin M)=rankTwoB M:=rfl

theorem rankTwo_space_cross_dim
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hDiag:rankTwoDiag∈L)
    (hSing:∀ M∈L,M.det=0):Module.finrank K (L.map rankTwoCrossLin)≤2:=by
  have hQ(M:L):rankTwoQ M.val=0:=
    (rankTwo_det_singular_line M.val (fun t=>hSing _ (L.add_mem M.property (L.smul_mem t hDiag)))).2
  have hp(M N:L):rankTwoQ (M.val+N.val)=0:=hQ (M+N)
  have hh:=cross_isotropic_span_le_two (fun M:L=>M.val) hQ hp
  have he:Submodule.span K (Set.range (fun M:L=>rankTwoCross M.val))=L.map rankTwoCrossLin:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨M,rfl⟩
      exact ⟨M.val,M.property,rfl⟩
    · rintro _ ⟨M,hM,rfl⟩
      exact Submodule.subset_span ⟨⟨M,hM⟩,rfl⟩
  rwa [he] at hh

set_option backward.isDefEq.respectTransparency false in
theorem rankTwo_b_full_graph
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hDiag:rankTwoDiag∈L)
    (hSing:∀ M∈L,M.det=0) (hB:Function.Surjective (rankTwoB.domRestrict L)):
    ∃ κ:K,∀ M∈L,rankTwoC M= ![-κ*(rankTwoB M 1),κ*(rankTwoB M 0)] := by
  classical
  let H:=L.map (rankTwoCrossLin (K:=K))
  let P:H→ₗ[K](Fin 2→K):=(rankTwoTopCross (K:=K)).comp H.subtype
  have hH:Module.finrank K H≤2:=rankTwo_space_cross_dim L hDiag hSing
  have hP:Function.Surjective P:=by
    intro v
    obtain ⟨M,hM⟩:=hB v
    exact ⟨⟨rankTwoCrossLin M.val,⟨M.val,M.property,rfl⟩⟩,hM⟩
  have hPinj:Function.Injective P:=by
    have hl:=LinearMap.finrank_le_finrank_of_surjective hP
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hl
    have he:Module.finrank K H=Module.finrank K (Fin 2→K):=by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hP
  obtain ⟨M0,hM0⟩:=hB (Pi.single 0 1)
  obtain ⟨M1,hM1⟩:=hB (Pi.single 1 1)
  have hq(M:L):rankTwoQ M.val=0:=(rankTwo_det_singular_line M.val (fun t=>hSing _ (L.add_mem M.property (L.smul_mem t hDiag)))).2
  have hB00: M0.val 0 2=1:=by simpa [rankTwoB] using congrFun hM0 0
  have hB01: M0.val 1 2=0:=by simpa [rankTwoB] using congrFun hM0 1
  have hB10: M1.val 0 2=0:=by simpa [rankTwoB] using congrFun hM1 0
  have hB11: M1.val 1 2=1:=by simpa [rankTwoB] using congrFun hM1 1
  have hC00:M0.val 2 0=0:=by simpa [rankTwoQ,hB00,hB01] using hq M0
  have hC11:M1.val 2 1=0:=by simpa [rankTwoQ,hB10,hB11] using hq M1
  let κ:=M0.val 2 1
  have hC10:M1.val 2 0=-κ:=by
    have hh:=hq (M0+M1)
    simp only [rankTwoQ,Submodule.coe_add,Matrix.add_apply,hB00,hB01,hB10,hB11,hC00,hC11,add_zero,zero_add,one_mul] at hh
    change M1.val 2 0+κ=0 at hh
    linear_combination hh
  refine ⟨κ,?_⟩
  intro M hM
  let x:=rankTwoB M 0
  let y:=rankTwoB M 1
  let z:H:=⟨rankTwoCrossLin M,⟨M,hM,rfl⟩⟩
  let z0:H:=⟨rankTwoCrossLin M0.val,⟨M0.val,M0.property,rfl⟩⟩
  let z1:H:=⟨rankTwoCrossLin M1.val,⟨M1.val,M1.property,rfl⟩⟩
  have heq:z=x • z0+y • z1:=by
    apply hPinj
    rw [map_add,map_smul,map_smul]
    change rankTwoB M=x • rankTwoB M0.val+y • rankTwoB M1.val
    change (rankTwoB.domRestrict L) M0=_ at hM0
    change (rankTwoB.domRestrict L) M1=_ at hM1
    have hM0':rankTwoB M0.val=Pi.single 0 1:=hM0
    have hM1':rankTwoB M1.val=Pi.single 1 1:=hM1
    rw [hM0',hM1']
    funext j;fin_cases j <;>simp [x,y,Pi.single_apply]
  have hcross:=congrArg Subtype.val heq
  change rankTwoCrossLin M=x • rankTwoCrossLin M0.val+y • rankTwoCrossLin M1.val at hcross
  have hc0:=congrFun hcross 2
  have hc1:=congrFun hcross 3
  change M 2 0=x*M0.val 2 0+y*M1.val 2 0 at hc0
  change M 2 1=x*M0.val 2 1+y*M1.val 2 1 at hc1
  rw [hC00,hC10,mul_zero,zero_add] at hc0
  rw [hC11,mul_zero,add_zero] at hc1
  funext j
  fin_cases j
  · change M 2 0=-κ*y;rw [hc0];ring
  · change M 2 1=κ*x;rw [hc1];ring

#print axioms rankTwo_space_cross_dim
#print axioms rankTwo_b_full_graph
end M3Native
