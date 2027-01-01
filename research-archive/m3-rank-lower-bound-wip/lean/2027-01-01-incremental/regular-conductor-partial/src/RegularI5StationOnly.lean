import RegularStationResponsePlane
import RegularStationBinaryResponse
/-! Station-only native response for two independent omitted quotient
factors. Both extra coefficients must vanish after projecting by
the full literal station pointbank, not merely after evaluating eta. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem two_extra_station_native
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (G J:Finset I)
    (hJ:activeSlice T (Matrix.vecMulVec a s)=J) (h3:J.card=3) (hsub:J⊆Gᶜ)
    (e f:I) (hef:e≠f) (heJ:e∉J) (hfJ:f∉J) (heG:e∉G) (hfG:f∉G)
    (hcover:∀ i∉G,i≠e→i≠f→i∈J)
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)])
    (B:Matrix (Fin 3) (Fin 3) K)
    (hgroup:∀ r:Fin 3→K,dotProduct r k=0→∀ i∈G,T.gamma (Matrix.vecMulVec a r) i*T.beta B i=0)
    (r:Fin 3→K) (hr:dotProduct r k=0):
    (∑ i:J,(T.gamma (Matrix.vecMulVec a r) i.val*T.beta B i.val)•T.U i.val)=Matrix.vecMulVec a r*B:=by
  classical
  let C:=Matrix.vecMulVec a r
  let S:=∑ i:J,(T.gamma C i.val*T.beta B i.val)•T.U i.val
  let x:=T.gamma C e*T.beta B e
  let y:=T.gamma C f*T.beta B f
  have hn:=h.mul_cycleCB C B
  simp_rw [mul_comm (T.beta B _) (T.gamma C _)] at hn
  have hsfull:(∑ i,(T.gamma C i*T.beta B i)•T.U i)=S+x•T.U e+y•T.U f:=by
    rw [←Finset.sum_subset (Finset.subset_univ (insert e (insert f J))) (fun i _ hi=>by
      have he:i≠e:=fun he=>hi (by simp [he])
      have hf:i≠f:=fun hf=>hi (by simp [hf])
      have hnJ:i∉J:=fun hh=>hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))
      have hiG:i∈G:=by by_contra heG';exact hnJ (hcover i heG' he hf)
      rw [hgroup r hr i hiG,zero_smul])]
    rw [Finset.sum_insert (by simp [hef,heJ]),Finset.sum_insert hfJ]
    dsimp [S,x,y]
    rw [Finset.sum_subtype J (fun _=>Iff.rfl)]
    abel
  rw [hsfull] at hn
  have hU:=rankOne_support3_bank h a s ha hs (by simp) (hJ.symm ▸ h3)
  have hS:S∈pointBank a:=by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    exact hU ▸ activeU_mem T _ i.val (hJ.symm ▸ i.property)
  have hCB:C*B∈pointBank a:=by
    rw [show C=Matrix.vecMulVec a r from rfl,Matrix.vecMulVec_mul]
    intro q
    exact Submodule.mem_span_singleton.mpr ⟨(Matrix.vecMul r B) q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
  let P:=(pointBank (Q:=Fin 3) a).mkQ
  have hp:=congrArg P hn
  rw [map_add,map_add,map_smul,map_smul,show P S=0 from by
    change S∈(pointBank a).mkQ.ker
    rw [Submodule.ker_mkQ]
    exact hS,
    show P (C*B)=0 from by
    change C*B∈(pointBank a).mkQ.ker
    rw [Submodule.ker_mkQ]
    exact hCB,zero_add] at hp
  have hrel:∑ i:Fin 2,(![x,y]:Fin 2→K) i•(![P (T.U e),P (T.U f)]:Fin 2→_ ) i=0:=by
    simp [Fin.sum_univ_two,hp]
  have hx:x=0:=(Fintype.linearIndependent_iff.mp hind) _ hrel 0
  have hy:y=0:=(Fintype.linearIndependent_iff.mp hind) _ hrel 1
  rwa [hx,hy,zero_smul,zero_smul,add_zero,add_zero] at hn

/-! Common conclusion once the native station-only identity has been
obtained, so the exact reciprocal evaluations work in either chart. -/
theorem station_response_plane_of_station_native
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (a s k:Fin 3→K) (ha:a≠0)
    (b d: (activeSlice T (Matrix.vecMulVec a s))→Fin 3→K)
    (hb:∀ j:(activeSlice T (Matrix.vecMulVec a s)),T.U j.val=Matrix.vecMulVec a (b j))
    (hrecip:∀ i j:(activeSlice T (Matrix.vecMulVec a s)),T.gamma (Matrix.vecMulVec a s) i.val*dotProduct (d i) (b j)=if i=j then 1 else 0)
    (B:Matrix (Fin 3) (Fin 3) K)
    (hnative:∀ r:Fin 3→K,dotProduct r k=0→
      (∑ i:(activeSlice T (Matrix.vecMulVec a s)),(T.gamma (Matrix.vecMulVec a r) i.val*T.beta B i.val)•T.U i.val)=Matrix.vecMulVec a r*B):
    ∀ j:(activeSlice T (Matrix.vecMulVec a s)),B.mulVec (d j)∈(K∙k)⊔(K∙(T.W j.val).mulVec a):=by
  classical
  intro j
  let H:Submodule K (Fin 3→K):=(K∙k)⊔(K∙(T.W j.val).mulVec a)
  change B.mulVec (d j)∈H
  rw [←laneAnnihilator_twice H]
  apply (Submodule.mem_dualAnnihilator (dotLin (B.mulVec (d j)))).mpr
  intro r hr
  have hrk:dotProduct r k=0:=(Submodule.mem_dualAnnihilator (dotLin r)).mp hr _ ((show K∙k≤H from le_sup_left) (Submodule.mem_span_singleton_self k))
  have hrW:dotProduct r ((T.W j.val).mulVec a)=0:=(Submodule.mem_dualAnnihilator (dotLin r)).mp hr _ ((show K∙(T.W j.val).mulVec a≤H from le_sup_right) (Submodule.mem_span_singleton_self _))
  let C:=Matrix.vecMulVec a r
  let J:=activeSlice T (Matrix.vecMulVec a s)
  let S:=∑ i:J,(T.gamma C i.val*T.beta B i.val)•T.U i.val
  have hn:S=C*B:=hnative r hrk
  have hn' := congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec (d j)) hn
  have hsz:S.mulVec (d j)=0:=by
    change (∑ i:J,(T.gamma C i.val*T.beta B i.val)•T.U i.val).mulVec (d j)=0
    rw [Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Matrix.smul_mulVec,hb i,Matrix.vecMulVec_mulVec]
    by_cases hij:i=j
    · subst i
      have hγ:T.gamma C j.val=0:=by
        change Matrix.trace (Matrix.vecMulVec a r*T.W j.val)=0
        rw [Matrix.trace_mul_comm]
        change tracePairLin (T.W j.val) (Matrix.vecMulVec a r)=0
        rw [tracePairLin_outer,←Matrix.dotProduct_mulVec,hrW]
      rw [hγ,zero_mul,zero_smul]
    · have hγ:T.gamma (Matrix.vecMulVec a s) j.val≠0:=by simpa [activeSlice] using j.property
      have hv:=hrecip j i
      rw [if_neg (Ne.symm hij)] at hv
      have he:dotProduct (b i) (d j)=0:=by rw [dotProduct_comm];exact (mul_eq_zero.mp hv).resolve_left hγ
      rw [he,op_smul_eq_smul,zero_smul,smul_zero]
  rw [hsz,←Matrix.mulVec_mulVec,show C=Matrix.vecMulVec a r from rfl,Matrix.vecMulVec_mulVec] at hn'
  rw [op_smul_eq_smul] at hn'
  have hdot:dotProduct r (B.mulVec (d j))=0:=((smul_eq_zero.mp hn'.symm).resolve_right ha)
  change dotProduct (B.mulVec (d j)) r=0
  rw [dotProduct_comm]
  exact hdot

#print axioms two_extra_station_native
#print axioms station_response_plane_of_station_native
end M3Atoms
