import NormalOriginalCapacity
/-! A saving class with a two-dimensional normal intersection would
put a seventh literal coefficient in a full-row four-space, either
already present or obtained by one exact held-pair replacement. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

set_option backward.isDefEq.respectTransparency false in
theorem normal_saving_k2_original_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:6≤L.card) (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=3) (hDel:∀ i∈L,T.V i∈N)
    (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L))
    (hRdef:R=(T.onFinset (Finset.univ\L)).rescaleU c)
    (hR:R.RestrictedExact (normalTests N))
    (a r:Fin 3→K) (hr:r≠0) (G:Finset (residualLabels L))
    (hG:G.card≤2) (hG0:G.Nonempty)
    (hSup:∀ i∉G,R.gamma (Matrix.vecMulVec a r) i=0)
    (hActive:∀ i∈G,R.gamma (Matrix.vecMulVec a r) i≠0)
    (hk:Module.finrank K ↥(N⊓stationaryRowBank r)=2):False:=by
  classical
  subst R
  let R:=(T.onFinset (Finset.univ\L)).rescaleU c
  let M:=N⊔stationaryRowBank r
  have hM:Module.finrank K M≤4:=by
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq N (stationaryRowBank r)
    rw [hN,stationaryRowBank_dim r hr,hk] at hh
    change Module.finrank K M+2=6 at hh
    omega
  have hDel':∀ i∈L,T.V i∈M:=fun i hi=>(le_sup_left : N≤M) (hDel i hi)
  by_cases hli:LinearIndependent K (fun i:↥G=>R.U i.val)
  · have hLit:=normal_stationary_independent_literals hR G a r hSup hActive hli
    obtain ⟨i,hi⟩:=hG0
    exact original_fullrow_four_extra_impossible h hI L hL r hr M le_sup_right hM hDel' i (hLit i hi)
  · let U:=activeU R G
    have hUdim:Module.finrank K U≤1:=by
      have hh:¬Fintype.card (↥G)≤Module.finrank K U:=fun hh=>hli (linearIndependent_iff_card_le_finrank_span.mpr hh)
      rw [Fintype.card_coe] at hh
      omega
    obtain ⟨i0,hi0⟩:=hG0
    let U0:=R.U i0
    have hU0:U0≠0:=residual_U_nonzero h hI L c hc i0
    have hU0mem:U0∈U:=Submodule.subset_span ⟨⟨i0,hi0⟩,rfl⟩
    have he:K∙U0=U:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hU0mem)
      (by rw [finrank_span_singleton hU0]; exact hUdim)
    have hprop(j:↥G):∃ d:K,R.U j.val=d • U0:=by
      have hj:R.U j.val∈U:=Submodule.subset_span ⟨j,rfl⟩
      rw [← he] at hj
      obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hj
      exact ⟨d,hd.symm⟩
    choose d hd using hprop
    let C:=Matrix.vecMulVec a r
    let Y:=∑ j:↥G,(R.gamma C j.val*d j) • R.V j.val
    have hYM:Y∈M:=normal_stationary_proportional_aggregate hR G a r hSup U0 hU0 d hd
    let J:=G.map (residualEmbed L)
    let coeff:I→K:=fun j=>if j∈J then T.gamma C j else 0
    have hj0:i0.val∈J:=Finset.mem_map.mpr ⟨i0,hi0,rfl⟩
    have hcoeff0:coeff i0.val≠0:=by
      have hh:=hActive i0 hi0
      change R.gamma C i0≠0 at hh
      have heq:R.gamma C i0=c i0*T.gamma C i0.val:=by rw [MatrixTape.rescaleU_gamma];rfl
      rw [heq] at hh
      simpa [coeff,hj0] using (fun hz=>hh (by rw [hz,mul_zero]):T.gamma C i0.val≠0)
    have hpair:∀ p q q' s,∑ j,coeff j*(T.U j p q*T.V j q' s)=U0 p q*Y q' s:=by
      intro p q q' s
      have hsum:(∑ j:I,coeff j*(T.U j p q*T.V j q' s))=
          ∑ j∈J,T.gamma C j*(T.U j p q*T.V j q' s):=by
        calc
          _=∑ j∈J,coeff j*(T.U j p q*T.V j q' s):=by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j hj hnot
            simp [coeff,hnot]
          _=_:=by
            apply Finset.sum_congr rfl
            intro j hj
            simp [coeff,hj]
      rw [hsum,show J=G.map (residualEmbed L) from rfl,Finset.sum_map]
      rw [Finset.sum_subtype G (fun _=>Iff.rfl)]
      have hterm(j:↥G):T.gamma C j.val.val*(T.U j.val.val p q*T.V j.val.val q' s)=
          U0 p q*((R.gamma C j.val*d j) • R.V j.val) q' s:=by
        have hγ:R.gamma C j.val=c j.val*T.gamma C j.val.val:=by rw [MatrixTape.rescaleU_gamma];rfl
        have hU:R.U j.val p q=(c j.val)⁻¹*T.U j.val.val p q:=rfl
        have hD:=congrFun (congrFun (hd j) p) q
        change R.U j.val p q=d j*U0 p q at hD
        rw [hU] at hD
        have hD':T.U j.val.val p q=c j.val*(d j*U0 p q):=by
          have hh:=congrArg (fun x:K=>c j.val*x) hD
          rw [← mul_assoc,mul_inv_cancel₀ (hc j.val),one_mul] at hh
          exact hh
        rw [hD',Matrix.smul_apply,smul_eq_mul,hγ]
        change T.gamma C j.val.val*(c j.val*(d j*U0 p q)*T.V j.val.val q' s)=
          U0 p q*((c j.val*T.gamma C j.val.val*d j)*T.V j.val.val q' s)
        ring
      change (∑ j:↥G,T.gamma C j.val.val*(T.U j.val.val p q*T.V j.val.val q' s))=U0 p q*Y q' s
      simp_rw [hterm]
      change _=U0 p q*(∑ j:↥G,(R.gamma C j.val*d j) • R.V j.val) q' s
      simp only [Matrix.sum_apply,Finset.mul_sum]
    exact normal_fullrow_add_rebase h hI r hr M le_sup_right hM L hL hDel' i0.val
      (Finset.mem_sdiff.mp i0.property).2 coeff hcoeff0 U0 Y hYM hpair

#print axioms normal_saving_k2_original_impossible
end M3Foundation
