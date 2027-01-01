import RationalSevenGroupExclusion

/-! Projected group bank cannot vanish everywhere: a quartic
that kills the at most four low directions would give a zero
native test on all high groups. This removes any high group
pair-independence or rank-one-locus assumption. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
theorem field_high_groups_cannot_all_vanish {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (f theta:Fin 3→K) (hft:dotProduct f theta≠0)
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) (hCI:LinearIndependent K C)
    (L:Finset (Fin n)) (hL:L.card≤4)
    (hHigh:∀ j∉L,∃ U:MatThree K,∀ i,g i=j→w i≠0→T.U i=sigma i • U)
    (hGroup:∀ j:Fin n,∀ s:Fin 3,∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f) s=0): False := by
  obtain ⟨x,hx,hxL⟩:=field_nonzero_quartic_killing_four t L hL
  let D:MatThree K:=∑ p:Fin 5,x p • C p
  have hD:D≠0:=by
    intro hz
    exact hx (funext fun p=>Fintype.linearIndependent_iff.mp hCI x hz p)
  have hGamma(i:I):T.gamma D i=w i*fieldQuarticEval t x (g i):=by
    change T.gammaLin (∑ p:Fin 5,x p • C p) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hC,
      conicWord,fieldQuarticEval,Finset.mul_sum]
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
          _=(fieldQuarticEval t x j*U.mulVec theta p)*(∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f s)) := by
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
#print axioms field_high_groups_cannot_all_vanish
end M3Integration
