import RelationProjectionBound
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
/-! Six overlapping column windows cannot span at most three dimensions
if four paired columns are independent and their physical aggregate has
dimension three. No differentiation or characteristic restrictions. -/
namespace M3Foundation
open Module Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem four_orbit_pairs_dependent (hV:Module.finrank K V=3) (D:Module.End K V)
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,D (a j.castSucc)=a j.succ)
    (hb:∀ j:Fin 3,D (b j.castSucc)=b j.succ) :
    ¬LinearIndependent K (fun j=>(a j,b j)) := by
  intro hi
  let p:=D.charpoly
  have hp:p.natDegree=3:=by rw [LinearMap.charpoly_natDegree,hV]
  have hlead:p.coeff 3=1:=by rw [←hp];exact D.charpoly_monic.coeff_natDegree
  have hCH:aeval D p=0:=D.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range' (show p.natDegree<4 by omega)] at hCH
  have hsum (x:V): (∑ j:Fin 4,p.coeff j.val • ((D^j.val) x))=0:=by
    have hh:=LinearMap.congr_fun hCH x
    rw [←Fin.sum_univ_eq_sum_range] at hh
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] using hh
  have hpa (j:Fin 4):(D^j.val) (a 0)=a j:=by
    fin_cases j
    · simp
    · simpa using ha 0
    · change (D^2) (a 0)=a 2
      rw [pow_two,Module.End.mul_apply,show D (a 0)=a 1 from ha 0,show D (a 1)=a 2 from ha 1]
    · change (D^(2+1)) (a 0)=a 3
      rw [pow_succ',Module.End.mul_apply,pow_two,Module.End.mul_apply,show D (a 0)=a 1 from ha 0,
        show D (a 1)=a 2 from ha 1,show D (a 2)=a 3 from ha 2]
  have hpb (j:Fin 4):(D^j.val) (b 0)=b j:=by
    fin_cases j
    · simp
    · simpa using hb 0
    · change (D^2) (b 0)=b 2
      rw [pow_two,Module.End.mul_apply,show D (b 0)=b 1 from hb 0,show D (b 1)=b 2 from hb 1]
    · change (D^(2+1)) (b 0)=b 3
      rw [pow_succ',Module.End.mul_apply,pow_two,Module.End.mul_apply,show D (b 0)=b 1 from hb 0,
        show D (b 1)=b 2 from hb 1,show D (b 2)=b 3 from hb 2]
  have hsa:=hsum (a 0)
  have hsb:=hsum (b 0)
  simp_rw [hpa] at hsa
  simp_rw [hpb] at hsb
  have hs:(∑ j:Fin 4,p.coeff j.val • (a j,b j))=0:=by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact hsa
    · rw [Prod.snd_sum]
      exact hsb
  have hbad:=Fintype.linearIndependent_iff.mp hi _ hs (3:Fin 4)
  exact one_ne_zero (hlead.symm.trans hbad)

theorem window_full_endpoint_impossible (R:Submodule K (V×V))
    (hV:Module.finrank K V=3) (hR:Module.finrank K R≤3)
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,(a j.castSucc,a j.succ)∈R)
    (hb:∀ j:Fin 3,(b j.castSucc,b j.succ)∈R)
    (hI:LinearIndependent K (fun j=>(a j,b j)))
    (hr:Module.finrank K ((LinearMap.fst K V V).comp R.subtype).range=3) : False := by
  let A: R→ₗ[K]V:=(LinearMap.fst K V V).comp R.subtype
  let B: R→ₗ[K]V:=(LinearMap.snd K V V).comp R.subtype
  have hd:=LinearMap.finrank_range_add_finrank_ker A
  change Module.finrank K A.range=3 at hr
  have hi:Function.Injective A:=LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hs:Function.Surjective A:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let e:=LinearEquiv.ofBijective A ⟨hi,hs⟩
  let D:=B.comp e.symm.toLinearMap
  have ht (x:R):D x.val.1=x.val.2:=by
    change B (e.symm (e x))=B x
    rw [LinearEquiv.symm_apply_apply]
  exact four_orbit_pairs_dependent hV D a b
    (fun j=>ht ⟨_,ha j⟩) (fun j=>ht ⟨_,hb j⟩) hI

theorem window_full_second_endpoint_impossible (R:Submodule K (V×V))
    (hV:Module.finrank K V=3) (hR:Module.finrank K R≤3)
    (a b:Fin 4→V)
    (ha:∀ j:Fin 3,(a j.castSucc,a j.succ)∈R)
    (hb:∀ j:Fin 3,(b j.castSucc,b j.succ)∈R)
    (hI:LinearIndependent K (fun j=>(a j,b j)))
    (hr:Module.finrank K ((LinearMap.snd K V V).comp R.subtype).range=3) : False := by
  let A: R→ₗ[K]V:=(LinearMap.snd K V V).comp R.subtype
  let B: R→ₗ[K]V:=(LinearMap.fst K V V).comp R.subtype
  change Module.finrank K A.range=3 at hr
  have hd:=LinearMap.finrank_range_add_finrank_ker A
  have hi:Function.Injective A:=LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hs:Function.Surjective A:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let e:=LinearEquiv.ofBijective A ⟨hi,hs⟩
  let D:=B.comp e.symm.toLinearMap
  have ht (x:R):D x.val.2=x.val.1:=by
    change B (e.symm (e x))=B x
    rw [LinearEquiv.symm_apply_apply]
  let ar:Fin 4→V:=a ∘ Fin.rev
  let br:Fin 4→V:=b ∘ Fin.rev
  have hai (j:Fin 3):D (ar j.castSucc)=ar j.succ:=by
    fin_cases j
    · exact ht ⟨_,ha 2⟩
    · exact ht ⟨_,ha 1⟩
    · exact ht ⟨_,ha 0⟩
  have hbi (j:Fin 3):D (br j.castSucc)=br j.succ:=by
    fin_cases j
    · exact ht ⟨_,hb 2⟩
    · exact ht ⟨_,hb 1⟩
    · exact ht ⟨_,hb 0⟩
  exact four_orbit_pairs_dependent hV D ar br hai hbi (hI.comp Fin.rev Fin.rev_injective)

#print axioms four_orbit_pairs_dependent
#print axioms window_full_endpoint_impossible
#print axioms window_full_second_endpoint_impossible
end M3Foundation
