import ChartZeroPVEndpoint730
import MixedProjectedRelations
import RankFiveSliceObstruction
/-! Scalar projection part of generalized chart0 PV exact7. The
outside label k may be 7. Both z0≠0 and c=0 are forced, not assumed. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem crossCol_outer730 (q a r:Fin 3→K) (j0 j s:Fin 3):
    crossCol q j0 j s (Matrix.vecMulVec a r)=(q j0*a j-q j*a j0)*r s:=by
  simp [crossCol,Matrix.vecMulVec_apply]
  ring

theorem chartZero_PV_projection730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T)
    (k:Fin 21) (hk:k∉({2,4,6,8,9,10,11}:Finset (Fin 21)))
    (p:Fin 3→K) (hp:p≠0)
    (A:Fin 21→K) (hA:∀i,A i=T.gamma (Matrix.vecMulVec ![C.c,-1,1] p) i)
    (hActive:A 8=1) (h4:A 4≠0)
    (hOld:∀i∈({2,6}:Finset (Fin 21)),∀j s,A i*crossCol ![C.c,-1,1] 2 j s (T.U i)=0)
    (hRel:∀i∈({9,10,11,k}:Finset (Fin 21)),∃w:K,∀j s,
      A i*crossCol ![C.c,-1,1] 2 j s (T.U i)=w*(A 4*crossCol ![C.c,-1,1] 2 j s (T.U 4)))
    (hSupp:∀i∉({2,4,6,8,9,10,11,k}:Finset (Fin 21)),A i=0):
    C.c=0∧ C.b*C.z0=1∧ A 2=0∧ A 9=0∧ A 10=0∧ A 11≠0:=by
  classical
  let q:Fin 3→K:=![C.c,-1,1]
  have h9:A 9=0:=by
    obtain ⟨w,hw⟩:=hRel 9 (by simp)
    have h1:=hw 1 1
    rw [C.U9,C.U4,crossCol_outer730,crossCol_outer730] at h1
    have hw0:w=0:=by
      have hh:w*A 4=0:=by simpa [vec0,vec1] using h1.symm
      exact (mul_eq_zero.mp hh).resolve_right h4
    have h2:=hw 0 2
    rw [C.U9,crossCol_outer730,hw0,zero_mul] at h2
    simpa [vec0] using h2
  have h10:A 10=0:=by
    obtain ⟨w,hw⟩:=hRel 10 (by simp)
    have h1:=hw 1 1
    rw [C.U10,C.U4,crossCol_outer730,crossCol_outer730] at h1
    have hw0:w=0:=by
      have hh:w*A 4=0:=by simpa [vec1,vec2] using h1.symm
      exact (mul_eq_zero.mp hh).resolve_right h4
    have h2:=hw 1 2
    rw [C.U10,crossCol_outer730,hw0,zero_mul] at h2
    simpa [vec1,vec2] using h2
  have h2:A 2=0:=by
    have hh:=hOld 2 (by simp) 0 0
    rw [C.U2,crossCol_outer730] at hh
    simpa [vec0] using hh
  have h11:A 11≠0:=by
    intro hz
    let f:Fin 21→K:=fun j=>A j*crossCol q 2 1 1 (T.U j)
    have hf4:f 4≠0:=by
      change A 4*crossCol q 2 1 1 (T.U 4)≠0
      rw [C.U4,crossCol_outer730]
      simpa [q,vec1] using h4
    have hzero:∑ i,f i•T.V i=0:=by
      have hh:=native_crossCol_zero h.rotate.rotate q p 2 1 1
      change ∑ i,(T.gamma (Matrix.vecMulVec q p) i*crossCol q 2 1 1 (T.U i))•T.V i=0 at hh
      simpa only [f,hA] using hh
    have hs:∀i,i≠4→i≠k→f i=0:=by
      intro i hi hk'
      by_cases hm:i∈({2,4,6,8,9,10,11,k}:Finset (Fin 21))
      · have hh:i=2∨i=6∨i=8∨i=9∨i=10∨i=11:=by
          simp at hm
          aesop
        rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
        · simp [f,h2]
        · exact hOld 6 (by simp) 1 1
        · change A 8*crossCol q 2 1 1 (T.U 8)=0
          rw [C.U8,crossCol_outer730]
          simp [q,vec0]
        · simp [f,h9]
        · simp [f,h10]
        · simp [f,hz]
      · simp [f,hSupp i hm]
    apply projected_pair_forbidden730 h.rotate.rotate vec1 ![1,1,0] vec1_ne730 v110_ne730 A1set
      C.stations.A1 (by decide) 4 k (by decide) _ f hf4 hs hzero
    intro hm
    apply hk
    simp [A1set] at hm
    rcases hm with rfl|rfl|rfl <;> decide
  obtain ⟨w,hw⟩:=hRel 11 (by simp)
  have he1:=hw 1 1
  have he2:=hw 1 2
  have he0:=hw 0 2
  rw [C.U11,C.U4,crossCol_outer730,crossCol_outer730] at he1 he2 he0
  have e1:-C.z0*A 11=w*A 4:=by simpa [vec2,vec1,mul_comm] using he1
  have e2:A 11= -C.b*(w*A 4):=by simpa [vec2,vec1,mul_comm,mul_left_comm,mul_assoc] using he2
  have e0: -C.c*A 11=0:=by simpa [vec2,vec1,mul_comm] using he0
  have hc:C.c=0:=neg_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right h11)
  have hbz:C.b*C.z0=1:=by
    rw [←e1] at e2
    apply (mul_right_cancel₀ h11)
    calc C.b*C.z0*A 11= -C.b*(-C.z0*A 11):=by ring
      _=A 11:=e2.symm
      _=1*A 11:=by rw [one_mul]
  exact ⟨hc,hbz,h2,h9,h10,h11⟩

#print axioms chartZero_PV_projection730
end M3Low223
