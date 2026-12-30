import NormalTripleRowCoordinates
import NormalTripleSaturation
import NormalTripleProjectionGuard
/-! Exact response obstruction shared by alternating and mixed normal
charts. The two outside physical tests belong to a small lifted bank,
whose sum with the deleted normals is still proper. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I J : Type*} [Field K] [IsAlgClosed K] [Fintype I] [Fintype J] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
theorem normal_matching_response_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (D:NormalComplement (J:=J) N) (eta:Fin 3→K) (heta0:eta≠0)
    (heta:Disjoint N (normalColumnBank eta))
    (r theta:Fin 2→Fin 3→K) (hr:LinearIndependent K r)
    (hη:∀ j,dotProduct (r j) eta=0) (hDη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (he:Module.finrank K (T.physicalE eta)=7)
    (hnz:∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta w i*T.beta B i=0)→B=0)
    (rows cols:Fin 3→Fin 3→K)
    (hrowdual:∀ i j,dotProduct (rows i) (cols j)=if i=j then 1 else 0)
    (hcols:LinearIndependent K (![cols 1,cols 2]:Fin 2→Fin 3→K))
    (G:(normalPhi D theta r (T.physicalE eta)).ker→ₗ[K]RowTriple (Fin 3→K))
    (hG:Function.Injective G)
    (h1:∀ x,rowCoordinatesEquiv rows cols hrowdual x.val.1.val=rowFirst (K:=K) (G x))
    (h2:∀ x,rowCoordinatesEquiv rows cols hrowdual x.val.2.val=rowSecond (K:=K) (G x))
    (hCorr:∀ j k (v:Fin 3→K),v=cols 1∨v=cols 2→
      dotProduct (Matrix.vecMul (r k) (D.basis j).val) v=0 ∨
        D.a j∈Submodule.span K ({cols 1,cols 2}:Set (Fin 3→K))) : False := by
  classical
  let E:=T.physicalE eta
  let R:=T.liftNormal D
  let L:=Submodule.span K (Set.range (R.physicalQ eta))
  obtain ⟨hEta,hE⟩:=h.normal_triple_response_space hi D eta heta0 heta hDη
  have hL:Module.finrank K L≤15:=(finrank_range_le_card (R.physicalQ eta)).trans hI
  have hk:=normalPhi_kernel_and_saturation D eta heta0 theta r hη hdual E he L hL hEta hE
  obtain ⟨hk8,F,hF,hshape⟩:=normalPhi_matching_shape D theta r E he hk.1
    (rowCoordinatesEquiv rows cols hrowdual) G hG h1 h2
  have hSat:=hk.2 hk8
  have hFnt:F≠⊤:=by
    intro htop
    rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hF
    omega
  obtain ⟨v,hv⟩:=Set.not_subset.mp (show ¬(Set.univ:Set (Fin 3→K))⊆F from fun htop=>hFnt (Submodule.eq_top_iff'.mpr (fun v=>htop (Set.mem_univ v))))
  obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hv.2
  obtain ⟨w,hw⟩:=dotLin_surjective f
  have hw0:w≠0:=by
    intro hz
    rw [hz] at hw
    apply hf
    rw [← hw]
    simp [dotLin]
  have hW(v:Fin 3→K) (hv:v∈F):dotProduct w v=0:=by
    change dotLin w v=0
    rw [hw]
    exact LinearMap.mem_ker.mp (hann hv)
  have hColsE (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E) :
      C.mulVec (cols 1)∈F∧C.mulVec (cols 2)∈F:=hshape C hC
  have hSpanE(C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E) (v:Fin 3→K)
      (hv:v∈Submodule.span K ({cols 1,cols 2}:Set (Fin 3→K))):C.mulVec v∈F:=by
    apply (show Submodule.span K ({cols 1,cols 2}:Set (Fin 3→K))≤F.comap C.mulVecLin from ?_) hv
    apply Submodule.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with hq|hq
    · subst q; exact (hColsE C hC).1
    · have hq':q=cols 2:=Set.mem_singleton_iff.mp hq
      subst q; exact (hColsE C hC).2
  have hZero(v:Fin 3→K) (hv:v=cols 1∨v=cols 2) (x:E×E) (k:Fin 2):
      tracePairLin ((normalPhi D theta r E x) k) (Matrix.vecMulVec v w)=0:=by
    have hvspan:v∈Submodule.span K ({cols 1,cols 2}:Set (Fin 3→K)):=by
      apply Submodule.subset_span
      rcases hv with hh|hh <;> simp [hh]
    have hb (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E):tracePairLin C (Matrix.vecMulVec v w)=0:=by
      rw [tracePairLin_outer,← Matrix.dotProduct_mulVec]
      exact hW _ (hSpanE C hC v hvspan)
    change tracePairMap ((if k=0 then x.1.val else x.2.val)-
      ∑ j,Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)) (Matrix.vecMulVec v w)=0
    rw [map_sub,LinearMap.sub_apply,map_sum,LinearMap.sum_apply]
    have hmain:tracePairMap (if k=0 then x.1.val else x.2.val) (Matrix.vecMulVec v w)=0:=by
      by_cases hk:k=0 <;> simp only [hk,if_true,if_false] <;> first | exact hb _ x.1.property | exact hb _ x.2.property
    rw [hmain]
    apply sub_eq_zero.mpr
    symm
    apply Finset.sum_eq_zero
    intro j hj
    change tracePairLin (Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)) (Matrix.vecMulVec v w)=0
    rw [tracePairLin_outer,Matrix.vecMul_vecMulVec,smul_dotProduct,smul_eq_mul]
    rcases hCorr j k v hv with h0|hd
    · rw [h0,mul_zero]
    · have hmem:normalPhiX D theta E x j∈F:=by
        change (dotProduct (D.s j) (theta 0) • x.1.val+dotProduct (D.s j) (theta 1) • x.2.val).mulVec (D.a j)∈F
        rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
        exact F.add_mem (F.smul_mem _ (hSpanE _ x.1.property _ hd)) (F.smul_mem _ (hSpanE _ x.2.property _ hd))
      rw [hW _ hmem,zero_mul]
  let S:=evalLineBank eta (cols 1)⊓evalLineBank eta (cols 2)
  have hSdim:Module.finrank K S≤5:=doubleEvalLineBank_dim_le_five eta (cols 1) (cols 2) heta0 hcols
  have hSup:=Submodule.finrank_sup_add_finrank_inf_eq S N
  have hSN:Module.finrank K ↥(S⊔N)≤8:=by omega
  apply h.normal_lifted_support_not_small D eta w hw0 hnz S hSN
  intro i hm
  have hEval(v:Fin 3→K) (hv:v=cols 1∨v=cols 2):(R.V i).mulVec v∈K∙eta := by
    apply vector_in_line_of_ann_pair eta heta0 r hr hη
    intro k
    have hQ:R.physicalQ eta i∈L:=Submodule.subset_span ⟨i,rfl⟩
    have hz:=normalPhi_saturated_annihilator D theta r E L hSat (Matrix.vecMulVec v w)
      (hZero v hv) (R.physicalQ eta i) hQ
    have hh:=congrFun hz k
    change dotProduct (r k) (R.physicalQ eta i (Matrix.vecMulVec v w))=0 at hh
    rw [MatrixTape.physicalQ_outer,dotProduct_smul,smul_eq_mul] at hh
    have hm':R.maskLin eta w i≠0:=hm
    exact (mul_eq_zero.mp hh).resolve_left hm'
  exact ⟨hEval (cols 1) (Or.inl rfl),hEval (cols 2) (Or.inr rfl)⟩

#print axioms normal_matching_response_impossible
end M3Foundation
