import E630Proof08A


/- Exact body of SliceProfile630.lean; imports hoisted. -/
/-! Exact finite arithmetic of the eight parameter patterns. SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem numeric_profile630 (x y z:K) (s u v k du dv:Nat)
    (hk:k=3+(if x*y≠0 then 1 else 0)+(if z≠0 then 1 else 0))
    (hdu:du=4+(if y≠0 then 1 else 0)+(if z≠0 then 1 else 0))
    (hdv:dv=4+(if x≠0 then 1 else 0)+(if z≠0 then 1 else 0))
    (hs:s≤8) (hu:k≤u) (hv:k≤v) (hlu:s≤u+1) (hlv:s≤v+1)
    (hSyl:u+v≤s+k)
    (hu4:du+u≤k+4→du+s≤5) (hu5:du+u≤k+5→du+s≤8) (hu6:du+u≤k+6→du+s≤10)
    (hv4:dv+v≤k+4→dv+s≤5) (hv5:dv+v≤k+5→dv+s≤8) (hv6:dv+v≤k+6→dv+s≤10):
    x≠0∧y≠0∧z≠0∧s=7∧u=6∧v=6∧k=5:=by
  by_cases hx:x=0 <;>by_cases hy:y=0 <;>by_cases hz:z=0 <;>
    simp [hx,hy,hz,mul_eq_zero] at hk hdu hdv ⊢ <;> omega

theorem slice_profile630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    sx630 T≠0∧sy630 T≠0∧sz630 T≠0∧(activeUnknown630 T).card=7∧
    Module.finrank K (labelSpan (K:=K) T.U (activeUnknown630 T))=6∧
    Module.finrank K (labelSpan (K:=K) T.V (activeUnknown630 T))=6∧(actualSlice630 C).rank=5:=by
  let G:=activeUnknown630 T
  let k:=(actualSlice630 C).rank
  let u:=Module.finrank K (labelSpan (K:=K) T.U G)
  let v:=Module.finrank K (labelSpan (K:=K) T.V G)
  have hk:k=3+(if sx630 T*sy630 T≠0 then 1 else 0)+(if sz630 T≠0 then 1 else 0):=
    slice_rank630 C.p (sx630 T) (sy630 T) (sz630 T)
  have hs:=Finset.card_le_card (activeUnknown_subset630 T)
  rw [unknown627_card] at hs
  have hu:=Submodule.finrank_mono (sliceUspace_le630 C)
  have hv:=Submodule.finrank_mono (sliceVspace_le630 C)
  rw [sliceUspace_rank630 C] at hu
  rw [sliceVspace_rank630 C] at hv
  obtain ⟨hu4,hu5,hu6⟩:=slice_U_budget630 C
  obtain ⟨hv4,hv5,hv6⟩:=slice_V_budget630 C
  exact numeric_profile630 (sx630 T) (sy630 T) (sz630 T) G.card u v k (dU630 T) (dV630 T)
    hk rfl rfl hs hu hv (active_lower_U630 C G (activeUnknown_subset630 T))
    (active_lower_V630 C G (activeUnknown_subset630 T)) (slice_sylvester630 C)
    hu4 hu5 hu6 hv4 hv5 hv6

#print axioms numeric_profile630
#print axioms slice_profile630
end M3Low630
