import RegularLawRankTransport
/-! The two literal row probes are indexed by old omitted supports,
actual opposite atoms, and arbitrary retained label subsets. All axes
have fixed projective representatives before the generic eta choice. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def retainedRowProbe (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (r:Fin 3→K):
    (Fin 3→K)→ₗ[K](I→K) where
  toFun x:=fun i=>if i∈H then dotProduct r ((T.U i).mulVec x) else 0
  map_add' x y:=by funext i;by_cases hi:i∈H <;> simp [hi,Matrix.mulVec_add,dotProduct_add,Pi.add_apply]
  map_smul' t x:=by funext i;by_cases hi:i∈H <;> simp [hi,Matrix.mulVec_smul,dotProduct_smul,Pi.smul_apply]

theorem retainedRowProbe_scale (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (r x:Fin 3→K) (s:K):
    retainedRowProbe T H (s•r) x=s•retainedRowProbe T H r x:=by
  funext i;by_cases hi:i∈H <;> simp [retainedRowProbe,hi,smul_dotProduct,Pi.smul_apply]

def FixedLawAxesGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ (O A H:Finset I) (k r v:Fin 3→K),k ≠ 0 → r ≠ 0 → v ≠ 0 → A.card = 3 →
    activeSlice T.rotate (Matrix.vecMulVec v r)=A→
    Module.finrank K (commonVKernel T.reverse.rotate O)=1→k∈commonVKernel T.reverse.rotate O→
    PairQuotientGeneric eta (retainedRowProbe T H k) (retainedRowProbe T H r) (retainedRowProbe T H k v)

theorem fixedLawAxes_open_actual (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→FixedLawAxesGeneric T eta:=by
  classical
  let J:=Finset I×Finset I×Finset I
  let k:J→Fin 3→K:=fun j=>kernelAxisChoice T.reverse.rotate j.1
  let v:J→Fin 3→K:=fun j=>stationAxisChoice T.rotate j.2.1
  let r:J→Fin 3→K:=fun j=>stationAxisChoice T.rotate.reverse.rotate j.2.1
  let P:J→(Fin 3→K)→ₗ[K](I→K):=fun j=>retainedRowProbe T j.2.2 (k j)
  let Q:J→(Fin 3→K)→ₗ[K](I→K):=fun j=>retainedRowProbe T j.2.2 (r j)
  obtain ⟨p,hp,hgen⟩:=pairQuotient_open_family P Q (fun j=>P j (v j))
  refine ⟨p,hp,fun eta he O A H k' r' v' hk hr hv hA hset hd hK=>?_⟩
  obtain ⟨a,ha,hk'⟩:=kernelAxisChoice_projective T.reverse.rotate O hd k' hk hK
  obtain ⟨b,hb,hv'⟩:=stationAxisChoice_projective h.rotate v' r' hv hr A hA hset
  obtain ⟨c,hc,hr'⟩:=stationAxisChoice_projective h.rotate.reverse.rotate r' v' hr hv A hA ((activeSlice_reverse_rotate_outer T.rotate v' r').trans hset)
  let j:J:=(O,A,H)
  have hg:=hgen eta he j
  change PairQuotientGeneric eta (P j) (Q j) (P j (v j)) at hg
  apply pairQuotientGeneric_transport eta (P j) (Q j) _ _ _ _ LinearMap.id Function.injective_id a c (a*b) ha hc (mul_ne_zero ha hb) _ _ _ hg
  · intro x
    rw [hk',retainedRowProbe_scale];rfl
  · intro x
    rw [hr',retainedRowProbe_scale];rfl
  · rw [hk',retainedRowProbe_scale,hv',map_smul,smul_smul]
    rfl

theorem exists_lowAtom_profile_lawAxes_source
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hI:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (r:MvPolynomial (Fin 3) K) (hr:r≠0):
    ∃ eta : Fin 3→K,∃ s:I→K,∃ u0:Fin 3→K,(∀ i,s i≠0)∧MvPolynomial.eval eta r≠0∧
      Nonempty (LowAtomNormalizedSource (T.rescaleU s) eta u0)∧FixedAxesGeneric (T.rescaleU s) eta∧
      FixedCrossAxesGeneric (T.rescaleU s) eta∧FixedLawAxesGeneric T eta∧
      firstSmallStationProfile (Module.finrank K ((T.rescaleU s).conductorD eta))
        (Module.finrank K ((T.rescaleU s).conductorE eta)) (Module.finrank K ((T.rescaleU s).secondZ eta)):=by
  obtain ⟨p,hp,hgen⟩:=fixedLawAxes_open_actual T hm.1
  obtain ⟨eta,s,u0,hs,he,hsrc,hAxes,hCross,hprof⟩:=exists_lowAtom_profile_combinedAxes_source hm hI hAtoms (p*r) (mul_ne_zero hp hr)
  rw [map_mul] at he
  exact ⟨eta,s,u0,hs,(mul_ne_zero_iff.mp he).2,hsrc,hAxes,hCross,hgen eta (mul_ne_zero_iff.mp he).1,hprof⟩

#print axioms fixedLawAxes_open_actual
#print axioms exists_lowAtom_profile_lawAxes_source
end M3Atoms
