import ZeroStationSevenGroupExclusion

/-! Any moving quartic chart with at most four low directions and
all projected aggregate columns zero is impossible, irrespective
of total node count. The actual seven-moment exclusion is a special
case; matched Hankel4 yields the same zero aggregate through nine
moments. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem zero_projected_group_moving_quartic_exclusion {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f theta:Fin 3→K) (hfe:dotProduct f eta=0) (hft:dotProduct f theta≠0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K)
    (hGroup:∀ j:Fin n,∀ s:Fin 3,∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f) s=0)
    (hA:∀ i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) (hCI:LinearIndependent K C)
    (L:Finset (Fin n)) (hL:L.card≤4)
    (hHigh:∀ j∉L,∃ U:MatThree K,∀ i,g i=j→w i≠0→T.U i=sigma i • U) : False := by
  obtain ⟨x,hx,hxL⟩:=nonzero_quartic_killing_four t L hL
  let D:MatThree K:=∑ p:Fin 5,x p • C p
  have hD:D≠0:=by
    intro hz
    exact hx (funext fun p=>Fintype.linearIndependent_iff.mp hCI x hz p)
  have hGamma(i:I):T.gamma D i=w i*quarticEval t x (g i):=by
    change T.gammaLin (∑ p:Fin 5,x p • C p) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hC,
      conicWord,quarticEval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hsum(p s:Fin 3):∑ i,T.gamma D i*((T.U i).mulVec theta p*((T.V i).transpose.mulVec f s))=0 := by
    let v:I→K:=fun i=>T.gamma D i*((T.U i).mulVec theta p*((T.V i).transpose.mulVec f s))
    have he:∀ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),v i=0 := by
      intro j
      by_cases hj:j∈L
      · apply Finset.sum_eq_zero
        intro i hi
        dsimp [v]
        rw [hGamma,(Finset.mem_filter.mp hi).2,hxL j hj,mul_zero,zero_mul]
      · obtain ⟨U,hU⟩:=hHigh j hj
        calc
          _=(quarticEval t x j*U.mulVec theta p)*(∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f s)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            dsimp [v]
            have hig: g i=j:=(Finset.mem_filter.mp hi).2
            rw [hGamma,hig]
            by_cases hw:w i=0
            · simp [hw]
            · rw [hU i hig hw,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
              ring
          _=0:=by rw [hGroup,mul_zero]
    have hh:(∑ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),v i)=∑ i,v i:=
      Finset.sum_fiberwise Finset.univ g v
    rw [←hh]
    simp [he]
  have hn:=native_weighted_dyad T h D theta f
  have hz:weightedDyad (T.gamma D) 1 (fun i=>(T.U i).mulVec theta) (fun i=>(T.V i).transpose.mulVec f)=0:=by
    ext p s
    simpa [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply] using hsum p s
  rw [hz] at hn
  exact (smul_ne_zero hft hD) hn.symm

set_option pp.fullNames true
#print axioms zero_projected_group_moving_quartic_exclusion
end M3Integration
