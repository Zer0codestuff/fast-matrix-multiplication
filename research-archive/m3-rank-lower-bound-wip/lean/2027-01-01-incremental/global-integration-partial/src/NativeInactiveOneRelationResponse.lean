import NativeInactiveBasisResponse

/-! Exact response equation with one inactive normal relation
(n16), valid for any finite response basis. The coefficient section
is linear, with no arbitrary chart rebase of the tape. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem inactive_oneRelation_native_response
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) {d:Nat}
    (B:Basis (Fin d) K (activeResponseSpace T G a L))
    (bank:({i // i∈(Finset.univ\G : Finset I)}→K)→ₗ[K]L)
    (hbank:Function.Surjective bank)
    (hbankVal:∀ v,(bank v).val=∑ i:{i // i∈(Finset.univ\G : Finset I)},v i • T.W i.val)
    (mu:{i // i∈(Finset.univ\G : Finset I)}→K) (hmu:mu≠0) (hker:bank.ker=K∙mu) :
    ∃ (sigma:L→ₗ[K]({i // i∈(Finset.univ\G : Finset I)}→K))
      (ell:({i // i∈(Finset.univ\G : Finset I)})→Matrix (Fin d) (Fin 3) K)
      (Z:L→MatThree K),
      Function.RightInverse sigma bank ∧
      ∀ j X,T.V j.val*X.val*T.U j.val=sigma X j • (1:MatThree K)+mu j • Z X-
        activeResponseMatrix T G a L B X*ell j := by
  let J:={i // i∈(Finset.univ\G : Finset I)}
  let P:=activeResponseMatrix T G a L B
  let D(q:Fin 3)(s:Fin d):L:=activeResponseSandwichToNormal T hT G a b hU L hW q (B s)
  obtain ⟨sigma,hsigma⟩:=bank.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hbank)
  have hsec(X:L):bank (sigma X)=X:=LinearMap.congr_fun hsigma X
  let ell(j:J):Matrix (Fin d) (Fin 3) K:=fun s q=>sigma (D q s) j
  let A(j:J)(X:L):MatThree K:=T.V j.val*X.val*T.U j.val
  let v(X:L)(p q:Fin 3):J→K:=fun j=>A j X p q
  let res(X:L)(p q:Fin 3):J→K:=
    v X p q-sigma (if p=q then X else 0)+∑ s:Fin d,P X p s • sigma (D q s)
  have hres(X:L)(p q:Fin 3):res X p q∈K∙mu := by
    have h:=native_sandwich T hT X.val q p
    let f:I→MatThree K:=fun i=>(T.V i*X.val*T.U i) p q • T.W i
    change (∑ i,f i)=if q=p then X.val else 0 at h
    have hsum:∑ i∈G,f i+∑ i∈Finset.univ\G,f i=∑ i,f i:=by rw [add_comm];exact Finset.sum_sdiff (Finset.subset_univ G)
    have heA:(∑ i∈G,f i)=((∑ s:Fin d,P X p s • D q s :L):MatThree K) := by
      have hh:=activeResponseSandwich_coordinate T hT G a b hU L hW B X p q
      change (∑ s:Fin d,P X p s • D q s :L)=_ at hh
      rw [hh]
      exact (activeResponseSandwich_exact T hT G a b hU L hW X p q).symm
    have heI:∑ i∈Finset.univ\G,f i=(bank (v X p q)).val:=by
      rw [hbankVal]
      exact Finset.sum_subtype (Finset.univ\G:Finset I) (fun _=>Iff.rfl) f
    rw [←hsum,heA,heI] at h
    have hL:(∑ s:Fin d,P X p s • D q s :L)+bank (v X p q)=if p=q then X else 0 := by
      apply Subtype.ext
      by_cases hEq:p=q
      · subst q;simpa using h
      · simpa [hEq,Ne.symm hEq] using h
    rw [←hker,LinearMap.mem_ker]
    change bank (v X p q-sigma (if p=q then X else 0)+∑ s:Fin d,P X p s • sigma (D q s))=0
    simp_rw [map_add,map_sub,map_sum,map_smul,hsec]
    rw [←hL]
    abel
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hmu
  let Z:L→MatThree K:=fun X p q=>(mu k)⁻¹*res X p q k
  refine ⟨sigma,ell,Z,hsec,?_⟩
  intro j X
  ext p q
  obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (hres X p q)
  have he1:=congrFun hr k
  have he2:=congrFun hr j
  change r*mu k=res X p q k at he1
  change r*mu j=res X p q j at he2
  have e:(mu k)⁻¹*(r*mu k)=r:=by field_simp [hk]
  have hz:Z X p q=r := by change (mu k)⁻¹*res X p q k=r;rw [←he1,e]
  change r*mu j=v X p q j-sigma (if p=q then X else 0) j+(∑ s:Fin d,P X p s • sigma (D q s)) j at he2
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he2
  change r*mu j=v X p q j-sigma (if p=q then X else 0) j+
    ∑ s:Fin d,P X p s*ell j s q at he2
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.one_apply,smul_eq_mul,hz]
  by_cases hpq:p=q
  · rw [if_pos hpq] at he2
    rw [if_pos hpq,mul_one]
    change v X p q j=sigma X j+mu j*r-_
    linear_combination -he2
  · rw [if_neg hpq,map_zero,Pi.zero_apply] at he2
    rw [if_neg hpq,mul_zero]
    change v X p q j=0+mu j*r-_
    linear_combination -he2

set_option pp.fullNames true
#print axioms inactive_oneRelation_native_response
end M3Integration
