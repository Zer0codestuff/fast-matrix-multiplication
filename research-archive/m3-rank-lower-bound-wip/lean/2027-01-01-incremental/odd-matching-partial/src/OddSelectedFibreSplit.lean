import StationaryFibre

/-! Any collection of individually closed literal fibres can be
split off at once. All other coordinates are assigned one fresh tag;
their projector is identity minus the sum of the closed projectors.
This requires no invariance of the entire original diagonal code. -/
open scoped BigOperators
namespace M3Odd222
open M3PlaneFilter M3SharpPlane
variable {K X:Type*} [Field K] [DecidableEq K] [Fintype X]

def selectedTag666 (t:X→K) (Q:Finset K) (fresh:K):X→K:=
  fun i=>if t i∈Q then t i else fresh

theorem selectedTag_closed666 (t:X→K) (Q:Finset K) (fresh:K) (hf:fresh∉Q)
    (D:Submodule K (X→K)) (hclosed:∀a∈Q,∀v∈D,fibreLin t a v∈D):
    ∀a v,v∈D→fibreLin (selectedTag666 t Q fresh) a v∈D:=by
  classical
  intro a v hv
  by_cases ha:a∈Q
  · have he:fibreLin (selectedTag666 t Q fresh) a v=fibreLin t a v:=by
      funext i
      by_cases hi:t i∈Q
      · simp [selectedTag666,fibreLin,fibrePart,hi]
      · have hia:t i≠a:=fun h=>hi (h.symm ▸ ha)
        have hfa:fresh≠a:=fun h=>hf (h.symm ▸ ha)
        simp [selectedTag666,fibreLin,fibrePart,hi,hia,hfa]
    rw [he]
    exact hclosed a ha v hv
  · by_cases he:a=fresh
    · subst a
      have hsum:fibreLin (selectedTag666 t Q fresh) fresh v=v-∑a∈Q,fibreLin t a v:=by
        funext i
        change fibrePart (selectedTag666 t Q fresh) fresh v i=v i-(∑a∈Q,fibreLin t a v) i
        rw [Finset.sum_apply]
        by_cases hi:t i∈Q
        · have hne:t i≠fresh:=fun h=>hf (h ▸ hi)
          rw [Finset.sum_eq_single (t i) (by
            intro b hb hne'
            simp [fibreLin,fibrePart,hne'.symm]) (fun h=>False.elim (h hi))]
          simp [selectedTag666,fibreLin,fibrePart,hi,hne]
        · have hs:∑a∈Q,fibreLin t a v i=0:=Finset.sum_eq_zero (fun b hb=>by
            have hne:t i≠b:=fun h=>hi (h.symm ▸ hb)
            simp [fibreLin,fibrePart,hne])
          simp [selectedTag666,fibrePart,hi,hs]
      rw [hsum]
      exact Submodule.sub_mem _ hv (Submodule.sum_mem _ (fun b hb=>hclosed b hb v hv))
    · have hzero:fibreLin (selectedTag666 t Q fresh) a v=0:=by
        funext i
        by_cases hi:t i∈Q
        · have hia:t i≠a:=fun h=>ha (h ▸ hi)
          simp [selectedTag666,fibreLin,fibrePart,hi,hia]
        · simp [selectedTag666,fibreLin,fibrePart,hi,Ne.symm he]
      rw [hzero]
      exact Submodule.zero_mem _

theorem selectedTag_exact666 (t:X→K) (Q:Finset K) (fresh:K) (hf:fresh∉Q)
    (a:K) (ha:a∈Q) (i:X):selectedTag666 t Q fresh i=a↔t i=a:=by
  by_cases hi:t i∈Q
  · simp [selectedTag666,hi]
  · have hia:t i≠a:=fun h=>hi (h.symm ▸ ha)
    have hfa:fresh≠a:=fun h=>hf (h.symm ▸ ha)
    simp [selectedTag666,hi,hia,hfa]

theorem selectedTag_fresh666 (t:X→K) (Q:Finset K) (fresh:K) (hf:fresh∉Q)
    (i:X):selectedTag666 t Q fresh i=fresh↔t i∉Q:=by
  by_cases hi:t i∈Q
  · have hne:t i≠fresh:=fun h=>hf (h ▸ hi)
    simp [selectedTag666,hi,hne]
  · simp [selectedTag666,hi]

#print axioms selectedTag_closed666
#print axioms selectedTag_exact666
#print axioms selectedTag_fresh666
end M3Odd222
