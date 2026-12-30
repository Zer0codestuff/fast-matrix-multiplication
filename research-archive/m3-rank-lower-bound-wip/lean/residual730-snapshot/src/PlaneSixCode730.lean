import PlaneSixRank730
import MixedCompanionSelector730
/-! For exact six, the full exterior relation space has dimension six;
its five-dimensional weighted probe space vanishes on the old triple.
Either the desired solo is dual-selectable, or the two generic probes
coincide and the relation hyperplane away from the solo is exactly
that stationary probe space. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem rank_five_hyperplane730 {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (R E:Submodule K X) (hE:E≤R) (hR:Module.finrank K R=6) (he:Module.finrank K E=5)
    (f:X→ₗ[K] K) (hzero:∀v∈E,f v=0) (hn:∃v∈R,f v≠0):
    E=R⊓f.ker:=by
  let g:=f.domRestrict R
  have hnon:g≠0:=by
    obtain ⟨v,hv,hnv⟩:=hn
    intro hz
    exact hnv (by have hh:=LinearMap.congr_fun hz ⟨v,hv⟩;exact hh)
  have hg:g.range=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    have hh:1≤Module.finrank K g.range:=by
      obtain ⟨v,hv,hnv⟩:=hn
      have hfv:g ⟨v,hv⟩≠0:=hnv
      have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self g ⟨v,hv⟩))
      rw [finrank_span_singleton hfv] at hh
      exact hh
    have hcap:=Submodule.finrank_le g.range
    rw [Module.finrank_self] at hcap ⊢
    omega
  have hsum:=LinearMap.finrank_range_add_finrank_ker g
  rw [hg,finrank_top,Module.finrank_self,hR] at hsum
  have hker:Module.finrank K g.ker=5:=by omega
  have heq:g.ker.map R.subtype=R⊓f.ker:=by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,LinearMap.mem_ker.mp hv⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨x,hx⟩,hf,rfl⟩
  have hdim:Module.finrank K ↥(R⊓f.ker)=5:=by
    rw [←heq,←(Submodule.equivMapOfInjective R.subtype Subtype.val_injective g.ker).finrank_eq,hker]
  exact Submodule.eq_of_le_of_finrank_le (le_inf hE (fun v hv=>hzero v hv)) (by rw [hdim,he])

theorem probe_union_rank730 {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (R E F:Submodule K X) (hE:E≤R) (hF:F≤R)
    (hR:Module.finrank K R=6) (he:Module.finrank K E=5) (hf:Module.finrank K F=5)
    (hne:E≠F):E⊔F=R:=by
  have hs:E⊔F≤R:=sup_le hE hF
  have hdim:Module.finrank K ↥(E⊔F)≥6:=by
    by_contra! hn
    have hEeq:E=E⊔F:=Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have hFeq:F=E⊔F:=Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact hne (hEeq.trans hFeq.symm)
  exact Submodule.eq_of_le_of_finrank_le hs (by omega)

theorem plane_six_probe_hyperplane730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:(Fin 3→K)) (hr:r≠0) (I₀ L:Finset (Fin 21)) (h6:I₀.card=6)
    (hI₀:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hRank:Module.finrank K (exteriorBeta T r (Finset.univ\I₀)).range=5)
    (hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r))
    (X:Fin 21) (hX:X∈L) (hXJ:X∈Finset.univ\I₀):
    let J:=Finset.univ\I₀
    let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
    let R:=exteriorRelations T J
    let coord:({i // i∈J}→K)→ₗ[K] K:=LinearMap.proj ⟨X,hXJ⟩
    (∃q p:(Fin 3→K),q≠0∧p≠0∧T.alpha (Matrix.vecMulVec q p) X=1∧∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0)∨
    (∃x y:(Fin 3→K),
      let u: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
      let v: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
      (∀j,u j≠0)∧(∀j,v j≠0)∧(∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j)∧
      D.map (diagLin u)=R⊓coord.ker∧D.map (diagLin v)=R⊓coord.ker):=by
  classical
  let J:=Finset.univ\I₀
  let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
  let R:=exteriorRelations T J
  let j:{i // i∈J}:=⟨X,hXJ⟩
  let coord:({i // i∈J}→K)→ₗ[K] K:=LinearMap.proj j
  have hz:∀i∉J,wRow T r i=0:=by
    intro i hi;apply hI₀
    by_contra hnot;exact hi (by simp [J,hnot])
  have hR:Module.finrank K R=6:=plane_six_relations_rank730 h r hr I₀ h6 hI₀
  by_cases hsel:∀w∈R,w j=0
  · left
    obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
    obtain ⟨q,hq,hp,hα,hs⟩:=exterior_physical_selector h r s0 hs0 J hz j hsel
    exact ⟨q,wRow T r X,hq,hp,hα,fun i hi hne=>hs ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
      (fun he=>hne (congrArg Subtype.val he))⟩
  · right
    obtain ⟨x,y,hx,hy,hsep⟩:=exists_separated_probe_rows T r J hn
    let u: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
    let v: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
    have he:D.map (diagLin u)≤R:=by
      rw [←weightMap_eq_diagLin];exact probeCode_le_relations h r J hz x
    have hf:D.map (diagLin v)≤R:=by
      rw [←weightMap_eq_diagLin];exact probeCode_le_relations h r J hz y
    have heu:Module.finrank K (D.map (diagLin u))=5:=by
      rw [←weightMap_eq_diagLin]
      exact (probeCode_finrank T r J x (fun i hi=>hx ⟨i,hi⟩)).trans hRank
    have hev:Module.finrank K (D.map (diagLin v))=5:=by
      rw [←weightMap_eq_diagLin]
      exact (probeCode_finrank T r J y (fun i hi=>hy ⟨i,hi⟩)).trans hRank
    have hzero:∀w∈D, w j=0:=fun w hw=>code_zero_on_station T r J L hrow w hw j hX
    have hzero' (f:{i // i∈J}→K) (w:{i // i∈J}→K) (hw:w∈D.map (diagLin f)):coord w=0:=by
      obtain ⟨z,hz,rfl⟩:=Submodule.mem_map.mp hw
      change f j*z j=0
      rw [hzero z hz,mul_zero]
    have hn0:∃w∈R,coord w≠0:=by
      push_neg at hsel
      exact hsel
    exact ⟨x,y,hx,hy,hsep,rank_five_hyperplane730 R _ he hR heu coord (hzero' u) hn0,
      rank_five_hyperplane730 R _ hf hR hev coord (hzero' v) hn0⟩

#print axioms rank_five_hyperplane730
#print axioms probe_union_rank730
#print axioms plane_six_probe_hyperplane730
end M3Low223
