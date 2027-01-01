import E1430Proof04A
import E1430Proof04B


/- Exact body of BPlaneEight1430.lean; imports hoisted. -/
/-! Full B-defined saturated plane and its exact two-group decomposition. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem plane_cap1430 {T:Tape730 (K:=K)} (h:T.BrentExact) (r:Fin 3→K) (hr:r≠0):
    (plane730 T r).card≤8:=by
  have he:=nonzeroForm_ker_finrank (dotLin r)
    (fun hz=>hr (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card] at he
  have hd:Module.finrank K (dotLin r).ker=2:=by simp at he;omega
  exact exact_plane_capacity8 h.rotate.rotate (by simp) _ hd _ (fun i hi=>
    (wRow_eq_zero_iff T r i).mp ((mem_plane730 T r i).mp hi))

theorem B_plane_exact8_1430 (R:Raw1430 K) (F:FramesB1430 R):
    plane730 (SB1430 R) (R.B.col 0)=IB8_1430:=by
  classical
  let T:=SB1430 R
  let r:=R.B.col 0
  let I₀:=plane730 T r
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hsub:IB7_1430⊆I₀:=fun i hi=>(mem_plane730 T r i).mpr (SB_IB7_plane1430 R F i hi)
  have hlo:=Finset.card_le_card hsub
  change 7≤I₀.card at hlo
  have hhi:I₀.card≤8:=plane_cap1430 hT r (R.B.colNZ 0)
  have h8:I₀.card=8:=by
    by_contra hn
    have hc:I₀.card=7:=by omega
    exact B_plane_exact7_impossible1430 R F (Finset.eq_of_subset_of_card_le hsub (by rw [hc];decide)).symm
  have hs0:=SB_C_support1430 R 0
  have hs1:=SB_C_support1430 R 1
  have hcross:=exact_saturated_plane8_no_cross hT (by simp) (R.B.row 0) (R.B.row 1)
    r (R.B.col 1) (R.B.rowNZ 0) (R.B.rowNZ 1) (R.B.colNZ 0) (R.B.colNZ 1)
    (by rw [hs0];decide) (by rw [hs1];decide) (by rw [hs0,hs1];decide)
    I₀ h8 (fun i hi=>(mem_plane730 T r i).mp hi)
  have hi:(8:Fin 21)∈I₀:=hcross (by rw [hs1];decide)
  have hnew:IB8_1430⊆I₀:=Finset.insert_subset_iff.mpr ⟨hi,hsub⟩
  exact (Finset.eq_of_subset_of_card_le hnew (by rw [h8];decide)).symm

theorem B_stationary_split1430 (R:Raw1430 K) (F:FramesB1430 R):
    Nonempty (EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430):=by
  classical
  let T:=SB1430 R
  let r:=R.B.col 0
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hP:=B_plane_exact8_1430 R F
  have hI₀:∀i∈IB8_1430,wRow T r i=0:=fun i hi=>(mem_plane730 T r i).mp (hP.symm▸hi)
  have hs:activeSlice T (Matrix.vecMulVec (R.B.row 0) r)=B0set1430:=SB_C_support1430 R 0
  obtain ⟨E⟩:=eight_split1430 (exact_minimal21 hT (by simp))
    (by simp) (by simp) (by simp) (by simp) (exact_plane_capacity8 hT.rotate.rotate (by simp))
    (exact_point_capacity3 hT.reverse.rotate (by simp)) (exact_fullrow_four_capacity hT (by simp))
    (R.B.row 0) r (R.B.rowNZ 0) (R.B.colNZ 0) (by rw [hs];decide) IB8_1430 (by decide) hI₀
  rw [hs] at E
  exact ⟨E⟩

#print axioms B_plane_exact8_1430
#print axioms B_stationary_split1430
end M3Low1430
