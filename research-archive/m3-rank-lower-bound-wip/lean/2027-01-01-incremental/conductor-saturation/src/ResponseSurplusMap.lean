import DualRangeBudget
import ResponseDualPair
import SecondResponseBudget
/-! Response quotient coordinates via the dual annihilator of a
two-word second-response space. The native three copies of R consume
3 dim R of the full response-span budget. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K Z I:Type*} [Field K] [AddCommGroup Z] [Module K Z]
  [Module.Finite K Z] [Fintype I]

def rowPairDot : ((Fin 3→K)×(Fin 3→K))→ₗ[K]Module.Dual K ((Fin 3→K)×(Fin 3→K)) where
  toFun c:={
    toFun x:=dotProduct c.1 x.1+dotProduct c.2 x.2
    map_add' x y:=by simp [dotProduct_add];ring
    map_smul' a x:=by simp [dotProduct_smul,smul_eq_mul];ring }
  map_add' c d:=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change dotProduct (c.1+d.1) x+dotProduct (c.2+d.2) y=
      (dotProduct c.1 x+dotProduct c.2 y)+(dotProduct d.1 x+dotProduct d.2 y)
    rw [add_dotProduct,add_dotProduct]
    ring
  map_smul' a c:=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change dotProduct (a•c.1) x+dotProduct (a•c.2) y=a*(dotProduct c.1 x+dotProduct c.2 y)
    rw [smul_dotProduct,smul_dotProduct]
    ring

theorem rowPairDot_injective : Function.Injective (rowPairDot (K:=K)) := by
  intro c d h
  apply Prod.ext
  · funext j
    have hh:=LinearMap.congr_fun h (Pi.single j (1:K),0)
    change dotProduct c.1 (Pi.single j 1)+dotProduct c.2 0=
      dotProduct d.1 (Pi.single j 1)+dotProduct d.2 0 at hh
    simpa [dotProduct_single_one] using hh
  · funext j
    have hh:=LinearMap.congr_fun h (0,Pi.single j (1:K))
    change dotProduct c.1 0+dotProduct c.2 (Pi.single j 1)=
      dotProduct d.1 0+dotProduct d.2 (Pi.single j 1) at hh
    simpa [dotProduct_single_one] using hh

theorem rowPairDot_surjective : Function.Surjective (rowPairDot (K:=K)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=rowPairDot (K:=K)) ?_).mp rowPairDot_injective
  exact (Subspace.dual_finrank_eq (K:=K) (V:=((Fin 3→K)×(Fin 3→K)))).symm

noncomputable def responseAnnSpace (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z) :
    Submodule K ((Fin 3→K)×(Fin 3→K)) :=
  (R.map (dualPairEval z0 z1)).dualAnnihilator.comap rowPairDot

theorem responseAnnSpace_spec (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z)
    (c:(Fin 3→K)×(Fin 3→K)) :
    c∈responseAnnSpace R z0 z1↔∀ r∈R,dotProduct c.1 (r z0)+dotProduct c.2 (r z1)=0 := by
  change rowPairDot c∈(R.map (dualPairEval z0 z1)).dualAnnihilator↔_
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h r hr
    exact h _ ⟨r,hr,rfl⟩
  · intro h r hr
    obtain ⟨f,hf,rfl⟩:=hr
    exact h f hf

theorem responseAnnSpace_dim (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z)
    (hZ:∀ z:Z,∃ a b:K,z=a•z0+b•z1) :
    Module.finrank K (responseAnnSpace R z0 z1)+Module.finrank K R=6 := by
  let L:=responseAnnSpace R z0 z1
  let E:=R.map (dualPairEval z0 z1)
  have he:Module.finrank K R=Module.finrank K E:=
    (Submodule.equivMapOfInjective _ (dualPairEval_injective z0 z1 hZ) R).finrank_eq
  have hh:L.map rowPairDot=E.dualAnnihilator:=by
    apply Submodule.map_comap_eq_self
    rw [LinearMap.range_eq_top.mpr rowPairDot_surjective];exact le_top
  have hL:Module.finrank K L=Module.finrank K E.dualAnnihilator:=by
    rw [←hh];exact (Submodule.equivMapOfInjective _ rowPairDot_injective L).finrank_eq
  have hd:=Subspace.finrank_add_finrank_dualAnnihilator_eq E
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  change Module.finrank K L+Module.finrank K R=6
  rw [hL,he]
  omega

noncomputable def responseAnnTest (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z) :
    (Fin 3→ responseAnnSpace R z0 z1)→ₗ[K]Module.Dual K (Z→ₗ[K]Matrix (Fin 3) (Fin 3) K) where
  toFun x:={
    toFun A:=∑ p:Fin 3,
      (dotProduct (x p).val.1 (fun s=>A z0 s p)+dotProduct (x p).val.2 (fun s=>A z1 s p))
    map_add' A B:=by
      change (∑ p:Fin 3,(dotProduct (x p).val.1 ((fun s=>A z0 s p)+(fun s=>B z0 s p))+
        dotProduct (x p).val.2 ((fun s=>A z1 s p)+(fun s=>B z1 s p))))=
        (∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>A z0 s p)+dotProduct (x p).val.2 (fun s=>A z1 s p)))+
        (∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>B z0 s p)+dotProduct (x p).val.2 (fun s=>B z1 s p)))
      simp only [dotProduct_add]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp;ring
    map_smul' a A:=by
      change (∑ p:Fin 3,(dotProduct (x p).val.1 (a•(fun s=>A z0 s p))+
        dotProduct (x p).val.2 (a•(fun s=>A z1 s p))))=
          a*(∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>A z0 s p)+dotProduct (x p).val.2 (fun s=>A z1 s p)))
      simp_rw [dotProduct_smul,smul_eq_mul,←mul_add,←Finset.mul_sum] }
  map_add' x y:=by
    apply LinearMap.ext
    intro A
    change (∑ p:Fin 3,(dotProduct ((x p).val.1+(y p).val.1) (fun s=>A z0 s p)+
      dotProduct ((x p).val.2+(y p).val.2) (fun s=>A z1 s p)))=
      (∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>A z0 s p)+dotProduct (x p).val.2 (fun s=>A z1 s p)))+
      (∑ p:Fin 3,(dotProduct (y p).val.1 (fun s=>A z0 s p)+dotProduct (y p).val.2 (fun s=>A z1 s p)))
    simp only [add_dotProduct]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp;ring
  map_smul' a x:=by
    apply LinearMap.ext
    intro A
    change (∑ p:Fin 3,(dotProduct (a•(x p).val.1) (fun s=>A z0 s p)+
      dotProduct (a•(x p).val.2) (fun s=>A z1 s p)))=
      a*(∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>A z0 s p)+dotProduct (x p).val.2 (fun s=>A z1 s p)))
    simp_rw [smul_dotProduct,smul_eq_mul,←mul_add,←Finset.mul_sum]

theorem responseAnnTest_ann (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z)
    (x:Fin 3→ responseAnnSpace R z0 z1)
    (A:Z→ₗ[K]Matrix (Fin 3) (Fin 3) K) (hA:A∈(combinedColumns (P:=Fin 3) R).range) :
    responseAnnTest R z0 z1 x A=0 := by
  obtain ⟨y,rfl⟩:=hA
  change (∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>combinedColumns R y z0 s p)+
      dotProduct (x p).val.2 (fun s=>combinedColumns R y z1 s p)))=0
  simp_rw [combinedColumns_apply]
  apply Finset.sum_eq_zero
  intro p hp
  exact (responseAnnSpace_spec R z0 z1 (x p).val).mp (x p).property _ (y p).property

namespace MatrixTape.BrentExact
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}

noncomputable def responseSurplusMap (h:T.BrentExact) (eta:Fin 3→K) (z0 z1:T.secondZ eta) [DecidableEq I] :
    (Fin 3→ responseAnnSpace (h.secondResponseSpace eta) z0 z1)→ₗ[K](I→K) :=
  coefficientPull (T.secondSpanMap eta) (responseAnnTest (h.secondResponseSpace eta) z0 z1)

theorem responseSurplusMap_formula (h:T.BrentExact) (eta:Fin 3→K) (z0 z1:T.secondZ eta)
    [DecidableEq I] (x:Fin 3→ responseAnnSpace (h.secondResponseSpace eta) z0 z1) (i:I) :
    h.responseSurplusMap eta z0 z1 x i =
      ∑ p:Fin 3,(z0.val i*dotProduct (x p).val.1 (fun s=>T.W i s p)+
        z1.val i*dotProduct (x p).val.2 (fun s=>T.W i s p)) := by
  change responseAnnTest (h.secondResponseSpace eta) z0 z1 x (T.secondSpanMap eta (Pi.single i (1:K)))=_
  change (∑ p:Fin 3,(dotProduct (x p).val.1 (fun s=>T.secondSpanMap eta (Pi.single i (1:K)) z0 s p)+
      dotProduct (x p).val.2 (fun s=>T.secondSpanMap eta (Pi.single i (1:K)) z1 s p)))=_
  simp_rw [T.secondSpanMap_single]
  change (∑ p:Fin 3,(dotProduct (x p).val.1 (z0.val i•(fun s=>T.W i s p))+
      dotProduct (x p).val.2 (z1.val i•(fun s=>T.W i s p))))=_
  simp [dotProduct_smul,smul_eq_mul]

theorem responseSurplusMap_budget (h:T.BrentExact) (hI:Fintype.card I=21) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) [DecidableEq I]
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6) :
    Module.finrank K (h.responseSurplusMap eta z0 z1).range+
      3*Module.finrank K (h.secondResponseSpace eta)≤15 := by
  classical
  let R:=h.secondResponseSpace eta
  let B:=(combinedColumns (P:=Fin 3) R).range
  have hB:B≤(T.secondSpanMap eta).range:=by
    rintro A ⟨x,rfl⟩
    change (∑ p:Fin 3,outerResponse (Pi.single p (1:K)) (x p).val)∈(T.secondSpanMap eta).range
    exact Submodule.sum_mem _ (fun p hp=>h.outerResponse_mem_secondSpan eta (Pi.single p 1) (x p))
  letI : Module.Free K R:=Module.Free.of_divisionRing K R
  letI : ∀ p:Fin 3,Module.Free K R:=fun _=>Module.Free.of_divisionRing K R
  have hb:Module.finrank K B=3*Module.finrank K R:=by
    change Module.finrank K (combinedColumns (P:=Fin 3) R).range=_
    rw [LinearMap.finrank_range_of_inj (combinedColumns_injective R),Module.finrank_pi_fintype (R:=K) (ι:=Fin 3) (M:=fun _=>R)]
    simp
  have hcap:=coefficientPull_range_budget (T.secondSpanMap eta) B hB (responseAnnTest R z0 z1)
    (fun x A hA=>responseAnnTest_ann R z0 z1 x A hA)
  change Module.finrank K (h.responseSurplusMap eta z0 z1).range+Module.finrank K B≤_ at hcap
  have hk:=Submodule.finrank_mono (h.mask_square_le_secondSpan_ker eta)
  have hd:=LinearMap.finrank_range_add_finrank_ker (T.secondSpanMap eta)
  rw [Module.finrank_fintype_fun_eq_card,hI] at hd
  change Module.finrank K (h.responseSurplusMap eta z0 z1).range+3*Module.finrank K R≤15
  omega
end MatrixTape.BrentExact

#print axioms responseAnnSpace_dim
#print axioms MatrixTape.BrentExact.responseSurplusMap_budget
end M3Foundation
