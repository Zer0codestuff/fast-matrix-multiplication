import E1430Proof03B
import E1430Proof02


/- Exact body of PairPlane1430.lean; imports hoisted. -/
/-! Pair planes, exact separation and reciprocal two-row restrictions. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem pair_not_parallel1430 {J:Type*} [Fintype J] [DecidableEq J]
    (v:J→Fin 3→K) (h:LinearIndependent K v) {i j:J} (hne:i≠j):
    v i∉K∙v j:=by
  intro hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  have hs (k:J) (d:K):∑l,(Pi.single k d:J→K) l • v l=d • v k:=by
    classical
    calc
      _ = (Pi.single k d:J→K) k • v k := Finset.sum_eq_single k (by
        intro l hl hn
        simp [Pi.single_apply,hn,Ne.symm hn]) (by simp)
      _ = _ := by simp
  let f:J→K:=(Pi.single i (1:K):J→K)-(Pi.single j c:J→K)
  have he:∑k,f k • v k=0:=calc
    _ = (∑k,(Pi.single i (1:K):J→K) k • v k)-(∑k,(Pi.single j c:J→K) k • v k) := by
      simp only [f,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    _ = _ := by rw [hs,hs,one_smul,hc,sub_self]
  have hz:=Fintype.linearIndependent_iff.mp h f he i
  simpa [f,Pi.single_apply,hne,Ne.symm hne] using hz

theorem pair_span_ker1430 (u v t:Fin 3→K) (hu:u≠0) (hv:v∉K∙u)
    (ht:t≠0) (h1:dotProduct t u=0) (h2:dotProduct t v=0):
    (K∙u)⊔(K∙v)=(dotLin t).ker:=by
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)
  · have hdim:=nonzeroForm_ker_finrank (dotLin t)
      (fun he=>ht (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    rw [Submodule.finrank_sup_span_singleton hv,finrank_span_singleton hu]
    omega

theorem separating_third_plane1430 (u v w t r:Fin 3→K) (hu:u≠0)
    (hwu:w∉K∙u) (ht:t≠0)
    (htu:dotProduct t u=0) (htv:dotProduct t v=0) (htw:dotProduct t w=0)
    (hru:dotProduct r u=0) (hrv:dotProduct r v≠0):dotProduct r w≠0:=by
  intro hz
  have he:=pair_span_ker1430 u w t hu hwu ht htu htw
  have hle:(K∙u)⊔(K∙w)≤(dotLin r).ker:=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hru)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
  have hm:v∈(dotLin t).ker:=htv
  rw [←he] at hm
  exact hrv (hle hm)

#print axioms pair_not_parallel1430
#print axioms pair_span_ker1430
#print axioms separating_third_plane1430
end M3Low1430
