import CoupledProductMoments

/-! Finite nodes of the actual coupled chart. Zero-word coordinates
are assigned zero moment weight, never a spurious evaluation ray.
The unique infinity station yields at least six finite directions. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I X:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X]

def chartFiniteNodes (d0 d1:I→K):Finset K:=
  (Finset.univ.filter (fun i=>d1 i≠0)).image (fun i=>d0 i/d1 i)

def chartPointWeight {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {eta:Fin 3→K}{G:Finset I}{j0:I}{Cstar:MatThree K}
    (D:StationCubicChart T eta G j0 Cstar) (i:I):K:=
  if D.d1 i≠0 then T.gamma (D.C 0) i*T.maskLin eta (D.u 0) i else
    T.gamma (D.C 3) i*T.maskLin eta (D.u 2) i

theorem station_chart_mask_formula {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {eta:Fin 3→K}{G:Finset I}{j0:I}{Cstar:MatThree K}
    (D:StationCubicChart T eta G j0 Cstar) (i:I) (c:K)
    (hc:(T.U i).mulVec eta=c • D.A (binaryQuadratic (D.d1 i) (D.d0 i))) :
    ∀ q:Fin 3,T.maskLin eta (D.u q) i=c*D.d1 i^(2-q.val)*D.d0 i^q.val := by
  have h:=congrArg D.A.symm hc
  rw [map_smul,D.A.symm_apply_apply] at h
  intro q
  have hh:=congrFun h q
  rw [D.physicalChart,←T.maskLin_dot] at hh
  rw [hh]
  fin_cases q <;> simp [binaryQuadratic,Pi.smul_apply,smul_eq_mul] <;> ring

theorem coupled_chart_affine_product (a b:K) (ha:a≠0) (j:Fin 4) (q:Fin 3) :
    a^(3-j.val)*b^j.val*(a^(2-q.val)*b^q.val)=a^5*(b/a)^(j.val+q.val) := by
  fin_cases j <;> fin_cases q <;> simp <;> field_simp [ha] <;> ring

theorem coupled_chart_product_coordinates {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {eta:Fin 3→K}{G:Finset I}{j0:I}{Cstar:MatThree K}
    (D:StationCubicChart T eta G j0 Cstar) (i:I) (j:Fin 4) (q:Fin 3) :
    T.gamma (D.C j) i*T.maskLin eta (D.u q) i=
      if D.d1 i≠0 then chartPointWeight D i*(D.d0 i/D.d1 i)^(j.val+q.val) else
        if j.val=3∧q.val=2 then chartPointWeight D i else 0 := by
  by_cases hfin:D.d1 i≠0
  · obtain ⟨c,hc,hA,hCoeff⟩:=D.activeCoordinates i (Or.inr hfin)
    have hMask:=station_chart_mask_formula D i c hA
    rw [if_pos hfin,chartPointWeight,if_pos hfin,hCoeff j,hMask q,hCoeff 0,hMask 0]
    simp only [Fin.val_zero,Nat.sub_zero,pow_zero,mul_one]
    fin_cases j <;> fin_cases q <;> simp <;> field_simp [hfin] <;> ring
  · have hfin0:D.d1 i=0:=not_ne_iff.mp hfin
    rw [if_neg hfin,chartPointWeight,if_neg hfin]
    by_cases h0:D.d0 i=0
    · rw [D.zeroCoordinates i h0 hfin0 j,D.zeroCoordinates i h0 hfin0 3,zero_mul,zero_mul]
      split <;> rfl
    · obtain ⟨c,hc,hA,hCoeff⟩:=D.activeCoordinates i (Or.inl h0)
      have hMask:=station_chart_mask_formula D i c hA
      rw [hCoeff j,hMask q,hCoeff 3,hMask 2]
      fin_cases j <;> fin_cases q <;> simp [hfin0]

theorem coupled_chart_finite_node_count
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta u0:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (j0:I) (hj0:j0∈activeSlice T (Matrix.vecMulVec a r))
    (D:StationCubicChart T eta (activeSlice T (Matrix.vecMulVec a r)) j0 (Matrix.vecMulVec a r))
    (hCoupled:(∃ k∈activeSlice T (Matrix.vecMulVec a r),D.d0 k≠0)∧
      (∀ i∈activeSlice T (Matrix.vecMulVec a r),D.d1 i=0)∧
      ∀ i,D.d0 i≠0→D.d1 i=0→i∈activeSlice T (Matrix.vecMulVec a r))
    (pi:(Fin 3→K)→ₗ[K]X) (hpi:pi eta=0) (hker:∀ x,pi x=0→x∈K∙eta) :
    6≤(chartFiniteNodes D.d0 D.d1).card := by
  let G:=activeSlice T (Matrix.vecMulVec a r)
  let S:=chartFiniteNodes D.d0 D.d1
  let n:=S.card
  let e:{z // z∈S}≃Fin n:=Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let t:Fin n→K:=fun j=>(e.symm j).val
  have ht:Function.Injective t:=Subtype.val_injective.comp e.symm.injective
  let node:I→Option (Fin n):=fun i=>if hi:D.d1 i≠0 then
    some (e ⟨D.d0 i/D.d1 i,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩) else none
  have hNode(i:I):node i=none↔D.d1 i=0:=by
    by_cases hi:D.d1 i≠0
    · simp [node,hi]
    · simp [node,show D.d1 i=0 from not_ne_iff.mp hi]
  have hProd(j:Fin 4)(q:Fin 3)(i:I):T.gamma (D.C j) i*T.maskLin eta (D.u q) i=
      match node i with
      | some g=>chartPointWeight D i*t g^(j.val+q.val)
      | none=>if j.val=3∧q.val=2 then chartPointWeight D i else 0 := by
    rw [coupled_chart_product_coordinates D i j q]
    by_cases hi:D.d1 i≠0
    · simp [node,t,hi]
    · simp [node,t,show D.d1 i=0 from not_ne_iff.mp hi]
  obtain ⟨k,hk,hk0⟩:=hCoupled.1
  have hk1:=hCoupled.2.1 k hk
  obtain ⟨c,hc,hA,hCoeff⟩:=D.activeCoordinates k (Or.inl hk0)
  have hCk:T.gamma (D.C 3) k≠0:=by rw [hCoeff 3];simpa using And.intro hc hk0
  have hMask:=station_chart_mask_formula D k c hA 2
  have hUk:T.maskLin eta (D.u 2) k≠0:=by rw [hMask];simpa using And.intro hc hk0
  have hCj:T.gamma (D.C 3) j0=0 := by
    have h0:D.d0∈coordinateKernel (T.conductorD eta) j0:=D.pairSpan ▸ Submodule.subset_span (by simp)
    have h1:D.d1∈coordinateKernel (T.conductorD eta) j0:=D.pairSpan ▸ Submodule.subset_span (by simp)
    exact D.zeroCoordinates j0 h0.2 h1.2 3
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
  let s:Fin 3→K:=Pi.single s0 1
  have hs:dotProduct r s≠0:=by simpa [s,dotProduct_single,mul_one] using hs0
  have hInf:=station_weighted_native_sum_nonzero T h eta u0 (D.u 2) s hn a r ha hr h3 (D.C 3) j0 k hj0 hk hCj hCk hUk hs pi hker
  let B:Fin n→X:=fun g=>momentBank node (fun i=>chartPointWeight D i • pi ((T.V i).mulVec s)) (some g)
  let Binf:=momentBank node (fun i=>chartPointWeight D i • pi ((T.V i).mulVec s)) none
  have hiEq:Binf=∑ i∈G,(T.gamma (D.C 3) i*T.maskLin eta (D.u 2) i) • pi ((T.V i).mulVec s) := by
    change (∑ i∈Finset.univ.filter (fun i=>node i=none),chartPointWeight D i • pi ((T.V i).mulVec s))=_
    have hsubset:G⊆Finset.univ.filter (fun i=>node i=none):=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hNode i).mpr (hCoupled.2.1 i hi)⟩
    rw [←Finset.sum_subset hsubset (fun i hi hnot=>by
      have hd1: D.d1 i=0:=(hNode i).mp (Finset.mem_filter.mp hi).2
      have hd0:D.d0 i=0:=by by_contra hn;exact hnot (hCoupled.2.2 i hn hd1)
      have hz:=D.zeroCoordinates i hd0 hd1 3
      simp [chartPointWeight,hd1,hz])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [chartPointWeight,hCoupled.2.1 i hi]
  have hBinf:Binf≠0:=hiEq.symm ▸ hInf
  exact six_moments_nonzero_infinity t ht B Binf hBinf (native_coupled_product_moments T h eta pi hpi D.C D.u s node t (chartPointWeight D) hProd)

set_option pp.fullNames true
#print axioms station_chart_mask_formula
#print axioms coupled_chart_affine_product
#print axioms coupled_chart_product_coordinates
#print axioms coupled_chart_finite_node_count
end M3Integration
