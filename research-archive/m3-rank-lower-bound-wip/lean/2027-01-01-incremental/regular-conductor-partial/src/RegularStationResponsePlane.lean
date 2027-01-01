import RegularTwoRulingNative
import AtomReciprocity
/-! Native station-only response at each reciprocal inner direction.
With one omitted extra outside the station column bank, all native
coefficients on that extra vanish whenever the retained products do. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem station_response_plane_of_retained_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (G:Finset I) (hG:(Gᶜ).card=4) (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e:I) (he0:e∉activeSlice T (Matrix.vecMulVec a s)) (heG:e∉G)
    (hcover:∀ i∉G,i≠e→i∈activeSlice T (Matrix.vecMulVec a s)) (hU:T.U e∉pointBank a)
    (b d: (activeSlice T (Matrix.vecMulVec a s))→Fin 3→K)
    (hb:∀ j:(activeSlice T (Matrix.vecMulVec a s)),T.U j.val=Matrix.vecMulVec a (b j))
    (hrecip:∀ i j:(activeSlice T (Matrix.vecMulVec a s)),T.gamma (Matrix.vecMulVec a s) i.val*dotProduct (d i) (b j)=if i=j then 1 else 0)
    (B:Matrix (Fin 3) (Fin 3) K)
    (hgroup:∀ r:Fin 3→K,dotProduct r k=0→∀ i∈G,T.gamma (Matrix.vecMulVec a r) i*T.beta B i=0) :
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
  have hn:=h.mul_cycleCB C B
  simp_rw [mul_comm (T.beta B _) (T.gamma C _)] at hn
  have hsfull:(∑ i,(T.gamma C i*T.beta B i)•T.U i)=S+(T.gamma C e*T.beta B e)•T.U e:=by
    rw [←Finset.sum_subset (Finset.subset_univ (insert e J)) (fun i _ hi=>by
      have he:i≠e:=fun he=>hi (by simp [he])
      have hnJ:i∉J:=fun hh=>hi (Finset.mem_insert_of_mem hh)
      have hiG:i∈G:=by by_contra heG';exact hnJ (hcover i heG' he)
      rw [hgroup r hrk i hiG,zero_smul]),Finset.sum_insert he0]
    dsimp [S,J]
    rw [Finset.sum_subtype (activeSlice T (Matrix.vecMulVec a s)) (fun _=>Iff.rfl)]
    exact add_comm _ _
  rw [hsfull] at hn
  have hS:S∈pointBank a:=by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    rw [hb i]
    intro q
    exact Submodule.mem_span_singleton.mpr ⟨b i q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
  have hCB:C*B∈pointBank a:=by
    rw [show C=Matrix.vecMulVec a r from rfl,Matrix.vecMulVec_mul]
    intro q
    exact Submodule.mem_span_singleton.mpr ⟨(Matrix.vecMul r B) q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
  have hscalar:T.gamma C e*T.beta B e=0:=by
    by_contra hne
    apply hU
    have hdiff: (T.gamma C e*T.beta B e)•T.U e∈pointBank a:=by
      rw [←add_sub_cancel_left S ((T.gamma C e*T.beta B e)•T.U e),hn]
      exact Submodule.sub_mem _ hCB hS
    have hx:=(pointBank a).smul_mem (T.gamma C e*T.beta B e)⁻¹ hdiff
    rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hx
  rw [hscalar,zero_smul,add_zero] at hn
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

#print axioms station_response_plane_of_retained_zero
end M3Atoms
