import ArbitraryPlaneFullA730
import StationaryProbes
/-! An actual full opposite station in the exterior forces one
stationary nonzero ratio class to have projected rank at least two. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem exterior_beta_rank_le_of_mod_row730 (T:Tape730 (K:=K)) (r:(Fin 3→K)) (hr:r≠0)
    (F G:Finset (Fin 21)) (h:∀i∈F,T.V i∈rowOnlyBank (K∙r)⊔activeV T G):
    Module.finrank K (exteriorBeta T r F).range≤Module.finrank K (exteriorBeta T r G).range:=by
  have he:rowOnlyBank (K∙r)⊔activeV T F≤rowOnlyBank (K∙r)⊔activeV T G:=by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i i.property
  have hdim:=Submodule.finrank_mono he
  rw [exterior_beta_rank_rowbank T r hr F,exterior_beta_rank_rowbank T r hr G,Fintype.card_fin] at hdim
  omega

theorem fullA_high_group730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p r:(Fin 3→K)) (hq:q≠0) (hp:p≠0) (hr:r≠0)
    (F J Z:Finset (Fin 21)) (hg:activeSlice T.rotate (Matrix.vecMulVec q p)=F) (h3:F.card=3)
    (hF:F⊆J) (hZ:Z⊆J) (hrow:∀i∈Z,T.V i∈rowOnlyBank (K∙r))
    (x y:(Fin 3→K))
    (u v:{i // i∈J}→K)
    (hu:∀i,u i=T.gamma (Matrix.vecMulVec x r) i)
    (hv:∀i,v i=T.gamma (Matrix.vecMulVec y r) i)
    (hun:∀i,u i≠0)
    (hsep:∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j)
    (fresh:K) (hfr:∀i,v i/u i≠fresh):
    let t:=fun i:{i // i∈J}=>v i/u i
    let τ:=markOld J Z t fresh
    ∃l∈(fibreValues τ).erase fresh,
      2≤Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range∧
      ∀i∈groupLabels J τ l,wRow T r i∈K∙p :=by
  classical
  let t:=fun i:{i // i∈J}=>v i/u i
  let τ:=markOld J Z t fresh
  have hW (i:Fin 21) (hi:i∈F):∃c:K,c≠0∧wRow T r i=c•p:=by
    obtain ⟨a,ha⟩:=atom_held_right_dyad h.rotate q p hq hp (by change (activeSlice T.rotate (Matrix.vecMulVec q p)).card=3;rwa [hg]) i (by change i∈activeSlice T.rotate (Matrix.vecMulVec q p);rwa [hg])
    have he:T.W i=Matrix.vecMulVec a p:=ha
    rw [wRow_outer _ _ _ _ _ he]
    refine ⟨dotProduct r a,?_,rfl⟩
    intro hz
    have hh:=hun ⟨i,hF hi⟩
    apply hh
    rw [hu,gamma_outer_wRow,wRow_outer _ _ _ _ _ he,hz,zero_smul,zero_dotProduct]
  obtain ⟨i0,hi0⟩:=Finset.card_pos.mp (by rw [h3];decide)
  let j: {i // i∈J}:=⟨i0,hF hi0⟩
  let l:=t j
  have hratio (i:Fin 21) (hi:i∈F):t ⟨i,hF hi⟩=l:=by
    obtain ⟨c,hc,he⟩:=hW i hi
    obtain ⟨b,hb,hb'⟩:=hW j.val (show j.val∈F from hi0)
    have hx:dotProduct p x≠0:=by
      intro hz
      apply hun ⟨i,hF hi⟩
      rw [hu,gamma_outer_wRow,he,smul_dotProduct,hz,smul_zero]
    change v ⟨i,hF hi⟩/u ⟨i,hF hi⟩=v j/u j
    rw [hv ⟨i,hF hi⟩,hu ⟨i,hF hi⟩,hv j,hu j]
    simp only [gamma_outer_wRow,he,hb',smul_dotProduct,smul_eq_mul]
    field_simp [hc,hb,hx] <;> ring
  have hfresh:l≠fresh:=hfr j
  have hFsub:∀i∈F,i∈Z∨i∈groupLabels J τ l:=by
    intro i hi
    by_cases hz:i∈Z
    · exact Or.inl hz
    · exact Or.inr ((groupLabels_mem_iff J τ l ⟨i,hF hi⟩).mpr (by simp [τ,markOld,hz,hratio i hi]))
  have hdim:=exterior_beta_rank_le_of_mod_row730 T r hr F (groupLabels J τ l) (by
    intro i hi
    rcases hFsub i hi with hz|hh
    · exact (show rowOnlyBank (K∙r)≤_ from le_sup_left) (hrow i hz)
    · exact (show activeV T (groupLabels J τ l)≤_ from le_sup_right) (Submodule.subset_span ⟨⟨i,hh⟩,rfl⟩))
  rw [fullA_exterior_rank730 h q p r hq hp hr F hg h3] at hdim
  have htag:l∈fibreValues τ:=by
    by_contra hn
    have hG:groupLabels J τ l=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      let k:{i // i∈J}:=⟨i,groupLabels_subset J τ l hi⟩
      exact hn (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(groupLabels_mem_iff J τ l k).mp hi⟩)
    rw [hG] at hdim
    have he:exteriorBeta T r (∅:Finset (Fin 21))=0:=by
      apply LinearMap.ext
      intro B
      funext i
      exact False.elim (Finset.notMem_empty i.val i.property)
    rw [he,LinearMap.range_zero,finrank_bot] at hdim
    omega
  refine ⟨l,Finset.mem_erase.mpr ⟨hfresh,htag⟩,hdim,?_⟩
  intro i hi'
  let k:{i // i∈J}:=⟨i,groupLabels_subset J τ l hi'⟩
  have hk:τ k=l:=(groupLabels_mem_iff J τ l k).mp hi'
  have hnZ:i∉Z:=by
    intro hh
    have he:τ k=fresh:=by simp [τ,markOld,hh,k]
    exact hfresh (hk.symm.trans he)
  have ht:t k=l:=by simpa [τ,markOld,hnZ,k] using hk
  have hh:wRow T r k∈K∙wRow T r j:=hsep k j ht
  obtain ⟨b,hb,hb'⟩:=hW j.val (show j.val∈F from hi0)
  rw [hb',Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hb)] at hh
  exact hh

#print axioms exterior_beta_rank_le_of_mod_row730
#print axioms fullA_high_group730
end M3Low223
