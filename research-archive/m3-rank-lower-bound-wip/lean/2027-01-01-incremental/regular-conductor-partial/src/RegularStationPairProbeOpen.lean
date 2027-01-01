import RegularFixedGenericSource
import RegularI5ThinMomentSource
/-! Pair-plane avoidance for the fixed station column and the
omitted V-kernel. A moving lift of a line modulo the special axis
can be annihilated generically only if it is literally annihilated
when both fixed images span a proper plane. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def StationPairProbeGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta a k:Fin 3→K):Prop:=
  ∀ i j:I,eta∉(K∙(T.V i).mulVec ((T.W j).mulVec a))⊔(K∙(T.V i).mulVec k)

def StationPairAxesGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ (J0 J:Finset I) (a r k:Fin 3→K),a ≠ 0 → r ≠ 0 → k ≠ 0 →J0.card=3→
    activeSlice T (Matrix.vecMulVec a r)=J0→Module.finrank K (commonVKernel T J)=1→k∈commonVKernel T J→
    StationPairProbeGeneric T eta a k

theorem two_line_span_proper (x y:Fin 3→K):((K∙x)⊔(K∙y))≠⊤:=by
  intro he
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (K∙x) (K∙y)
  rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hx:Module.finrank K (K∙x)≤1:=(finrank_span_le_card _).trans (by simp)
  have hy:Module.finrank K (K∙y)≤1:=(finrank_span_le_card _).trans (by simp)
  omega

theorem station_pair_axes_open_actual (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→StationPairAxesGeneric T eta:=by
  classical
  let J:=(Finset I×Finset I)×I×I
  let D:J→Submodule K (Fin 3→K):=fun j=>
    (K∙(T.V j.2.1).mulVec ((T.W j.2.2).mulVec (stationAxisChoice T j.1.1)))⊔
    (K∙(T.V j.2.1).mulVec (kernelAxisChoice T j.1.2))
  obtain ⟨p,hp,hgen⟩:=finite_proper_subspace_avoidance_open D
  refine ⟨p,hp,fun eta he J0 O a r k ha hr hk hJ hset hd hK i j=>?_⟩
  obtain ⟨x,hx,hax⟩:=stationAxisChoice_projective h a r ha hr J0 hJ hset
  obtain ⟨y,hy,hky⟩:=kernelAxisChoice_projective T O hd k hk hK
  rw [hax,hky,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Submodule.span_singleton_smul_eq hx.isUnit,Submodule.span_singleton_smul_eq hy.isUnit]
  exact hgen eta he ((J0,O),i,j) (two_line_span_proper _ _)

theorem StationPairProbeGeneric.rescaleU
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta a k:Fin 3→K}
    (h:StationPairProbeGeneric T eta a k) (s:I→K) (hs:∀ i,s i≠0):
    StationPairProbeGeneric (T.rescaleU s) eta a k:=by
  intro i j
  change eta∉(K∙(T.V i).mulVec ((s j•T.W j).mulVec a))⊔(K∙(T.V i).mulVec k)
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,Submodule.span_singleton_smul_eq (hs j).isUnit]
  exact h i j

theorem StationPairProbeGeneric.gaugePS
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta a k:Fin 3→K}
    (h:StationPairProbeGeneric T eta a k) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hLi:Li*L=1) (hR:R*Ri=1):
    StationPairProbeGeneric (T.gaugePS L Li R Ri) eta (L.mulVec a) (Ri.mulVec k):=by
  intro i j
  have hW:((T.gaugePS L Li R Ri).W j).mulVec (L.mulVec a)=Ri.mulVec ((T.W j).mulVec a):=by
    change (Ri*T.W j*Li).mulVec (L.mulVec a)=Ri.mulVec ((T.W j).mulVec a)
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,hLi,Matrix.mul_one]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  have hV(x:Fin 3→K):((T.gaugePS L Li R Ri).V i).mulVec (Ri.mulVec x)=(T.V i).mulVec x:=by
    change (T.V i*R).mulVec (Ri.mulVec x)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hR,Matrix.mul_one]
  rw [hW,hV,hV]
  exact h i j

theorem StationPairProbeGeneric.literal_lift_annihilation
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta a k:Fin 3→K}
    (h:StationPairProbeGeneric T eta a k) (i j:I) (x:Fin 3→K)
    (hX:x∈(K∙(T.W j).mulVec a)⊔(K∙k))
    (hV:(T.V i).mulVec x∈K∙eta):
    (T.V i).mulVec x=0:=by
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hX
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hv
  have hIm:(T.V i).mulVec x∈(K∙(T.V i).mulVec ((T.W j).mulVec a))⊔(K∙(T.V i).mulVec k):=by
    rw [←he,←hc,←hd,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    exact Submodule.add_mem _ ((show (K∙(T.V i).mulVec ((T.W j).mulVec a))≤_ from le_sup_left) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      ((show (K∙(T.V i).mulVec k)≤_ from le_sup_right) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hV
  by_cases ht0:t=0
  · rw [←ht,ht0,zero_smul]
  · have hh:=((K∙(T.V i).mulVec ((T.W j).mulVec a))⊔(K∙(T.V i).mulVec k)).smul_mem t⁻¹ hIm
    rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul] at hh
    exact False.elim (h i j hh)

#print axioms station_pair_axes_open_actual
#print axioms StationPairProbeGeneric.literal_lift_annihilation
end M3Atoms
