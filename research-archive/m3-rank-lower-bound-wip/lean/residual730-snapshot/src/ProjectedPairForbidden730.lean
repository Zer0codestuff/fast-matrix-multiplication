import MixedCompanionSelector730
import MixedProjectedRelations
/-! A projected native identity supported on one old and one exterior
label forces the exterior W factor into the already filled old point
bank. This excludes a singleton exterior projected coefficient even
when that exterior label is another station's solo. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem projected_pair_forbidden730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (t b:Fin 3→K) (ht:t≠0) (hb:b≠0) (L:Finset (Fin 21))
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L) (h3:L.card=3)
    (l k:Fin 21) (hl:l∈L) (hk:k∉L)
    (f:Fin 21→K) (hfl:f l≠0) (hs:∀i,i≠l→i≠k→f i=0)
    (hz:∑ i,f i•T.W i=0):False:=by
  classical
  have hne:l≠k:=fun he=>hk (he ▸ hl)
  have he:∑ i∈({l,k}:Finset (Fin 21)),f i•T.W i=∑i,f i•T.W i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have h1:i≠l:=fun hh=>hnot (by simp [hh])
    have h2:i≠k:=fun hh=>hnot (by simp [hh])
    rw [hs i h1 h2,zero_smul]
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hz] at he
  have hw:T.W l≠0:=minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) l
  have hfk:f k≠0:=by
    intro hh
    rw [hh,zero_smul,add_zero] at he
    exact smul_ne_zero hfl hw he
  obtain ⟨hWL,_⟩:=exact_old_W_bank730 h t b ht hb L hL h3
  have hrel:f k•T.W k= -(f l•T.W l):=eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)
  have hmem:T.W k∈pointBank t:=by
    apply (Submodule.smul_mem_iff _ hfk).mp
    rw [hrel]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hWL l hl))
  have hcap:=exact_point_capacity3 h.rotate.rotate (by simp) t ht (insert k L) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hm
    · exact hmem
    · exact hWL i hm)
  rw [Finset.card_insert_of_notMem hk,h3] at hcap
  omega

theorem pointBank_outer730 (a r:Fin 3→K):Matrix.vecMulVec a r∈pointBank a:=by
  intro j
  exact Submodule.mem_span_singleton.mpr ⟨r j,by funext i;simp [Matrix.vecMulVec_apply,mul_comm]⟩

theorem pointBank_outer_col730 (a r q:Fin 3→K) (hr:r≠0)
    (h:Matrix.vecMulVec a r∈pointBank q):a∈K∙q:=by
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hr
  have hh:=h i
  have he:(fun p=>Matrix.vecMulVec a r p i)=r i•a:=by
    funext j;simp [Matrix.vecMulVec_apply,mul_comm]
  rw [he] at hh
  exact (Submodule.smul_mem_iff _ hi).mp hh

#print axioms projected_pair_forbidden730
#print axioms pointBank_outer730
#print axioms pointBank_outer_col730
end M3Low223
