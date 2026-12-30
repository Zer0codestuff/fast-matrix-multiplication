import NormalTripleResponseKernel
/-! Response-space bound on a nonrectangular codimension-three
residual, with the exact normal-column disjointness guard. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]

theorem MatrixTape.RestrictedExact.normal_physicalQ_sum_conductor_disjoint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (D : NormalComplement (J:=J) N)
    (eta : Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) (d : I→K)
    (C : (Fin 3→K)→Matrix (Fin 3) (Fin 3) K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (theta : Fin 3→K) (u : Fin 3→K) :
    let R:=T.liftNormal D
    (∑ i,(d i*R.alpha (outerColumnLin theta u) i) • R.physicalQ eta i)=
      physicalRankMap (C u) theta-∑ j,D.correction (C u) theta j := by
  classical
  dsimp only
  let R:=T.liftNormal D
  apply linearMap_ext_outer
  intro a v
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M.mulVec a)
    (h.liftNormal_cycleAC D (outerColumnLin theta u) (C v))
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec] at he
  have hCR : ∀ v i,R.gamma (C v) i=R.maskLin eta v i*d i := hC
  change (∑ i,(R.gamma (C v) i*R.alpha (outerColumnLin theta u) i) • (R.V i).mulVec a)=_ at he
  simp_rw [hCR] at he
  change (∑ i,(d i*R.alpha (outerColumnLin theta u) i) • R.physicalQ eta i) (Matrix.vecMulVec a v)=
    (physicalRankMap (C u) theta-∑ j,D.correction (C u) theta j) (Matrix.vecMulVec a v)
  simp_rw [LinearMap.sum_apply,LinearMap.smul_apply,R.physicalQ_outer,smul_smul]
  have hs : (∑ i,(d i*R.alpha (outerColumnLin theta u) i*R.maskLin eta v i) • (R.V i).mulVec a)=
    ∑ i,(R.maskLin eta v i*d i*R.alpha (outerColumnLin theta u) i) • (R.V i).mulVec a := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [hs,he,outerColumnLin_apply,Matrix.vecMulVec_mul,D.project_outer_eval,
    h.conductor_reciprocity_disjoint eta heta0 heta d C hC]
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,D.correction_outer]
  change _=tracePairLin (C u) (Matrix.vecMulVec a v) • theta-_
  rw [tracePairLin_outer]


theorem MatrixTape.normal_finrank_physicalE_of_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hi:Function.Injective T.gammaLin) (eta:Fin 3→K) :
    Module.finrank K (T.physicalE eta)=Module.finrank K (T.conductorE eta) := by
  have hm:=(Submodule.equivMapOfInjective T.gammaLin hi (T.physicalE eta)).finrank_eq
  have he:(T.physicalE eta).map T.gammaLin=T.conductorE eta:=
    Submodule.map_comap_eq_self (T.conductorE_le_testCode eta)
  rwa [he] at hm

theorem MatrixTape.RestrictedExact.normal_triple_response_space
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (hi:Function.Injective T.gammaLin)
    (D:NormalComplement (J:=J) N) (eta:Fin 3→K) (heta0:eta≠0)
    (heta:Disjoint N (normalColumnBank eta)) (hη:∀ j,dotProduct (D.s j) eta=0) :
    let R:=T.liftNormal D
    let L:=Submodule.span K (Set.range (R.physicalQ eta))
    (∀ C,physicalRankMap C eta∈L)∧
    (∀ C∈T.physicalE eta,∀ ξ,D.adjustedTwo ξ C∈L) := by
  classical
  dsimp only
  let R:=T.liftNormal D
  let L:=Submodule.span K (Set.range (R.physicalQ eta))
  constructor
  · intro C
    rw [← h.normal_physicalQ_sum_gamma D eta hη C]
    exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  · intro C hC ξ
    let F:=L.comap (D.adjustedTwo ξ)
    have hle:T.conductorE eta≤F.map T.gammaLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,hm,d,hd,rfl⟩
      obtain ⟨u,rfl⟩:=hm
      obtain ⟨C',hrep⟩:=T.exists_conductor_rep eta d hd
      have hmem : D.adjustedTwo ξ (C' u)∈L := by
        rw [D.adjustedTwo_apply,← h.normal_physicalQ_sum_conductor_disjoint D eta heta0 heta d C' hrep ξ u]
        exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
      exact ⟨C' u,hmem,funext (hrep u)⟩
    obtain ⟨C',hmem,he⟩:=hle hC
    exact hi he ▸ hmem

theorem MatrixTape.RestrictedExact.normal_triple_physical_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hi:Function.Injective T.gammaLin)
    (D:NormalComplement (J:=Fin 3) N)
    (eta:Fin 3→K) (r theta:Fin 2→Fin 3→K) (heta0:eta≠0)
    (heta:Disjoint N (normalColumnBank eta))
    (hη:∀ j,dotProduct (D.s j) eta=0) (hη':∀ j,dotProduct (r j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0) :
    2*Module.finrank K (T.conductorE eta)≤Fintype.card I := by
  let R:=T.liftNormal D
  let L:=Submodule.span K (Set.range (R.physicalQ eta))
  obtain ⟨hEta,hE⟩:=h.normal_triple_response_space hi D eta heta0 heta hη
  have hL:Module.finrank K L≤Fintype.card I:=finrank_range_le_card (R.physicalQ eta)
  have hh:=normal_pair_response_dimension_any D eta theta r heta0 hη' hdual (T.physicalE eta) L hEta hE
  rw [T.normal_finrank_physicalE_of_injective hi eta] at hh
  change 9+2*Module.finrank K (T.conductorE eta)≤Module.finrank K L+9 at hh
  omega

#print axioms MatrixTape.RestrictedExact.normal_physicalQ_sum_conductor_disjoint
#print axioms MatrixTape.RestrictedExact.normal_triple_physical_bound
end M3Foundation
