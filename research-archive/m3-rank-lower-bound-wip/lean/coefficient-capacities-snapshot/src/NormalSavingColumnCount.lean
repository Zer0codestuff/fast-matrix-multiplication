import NormalSavingFamilyCount
/-! At most four size-two saving groups can have their unique normal
column on one physical line: the literal first factors lie in the
original sharp row-plane-eight bank. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3SharpPlane
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem original_U_rowplane_residual_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L))
    (hRdef:R=(T.onFinset (Finset.univ\L)).rescaleU c)
    (t:Fin 3→K) (ht:t≠0) (G:Finset (residualLabels L))
    (hG:∀ i∈G,R.U i∈rowOnlyBank (P:=Fin 3) (dotLin t).ker):G.card≤8:=by
  classical
  subst R
  let R:=(T.onFinset (Finset.univ\L)).rescaleU c
  let H:Submodule K (Fin 3→K):=(dotLin t).ker
  let J0:=G.map (residualEmbed L)
  have hp:planeGroup T.reverse.rotate.rotate H J0:=by
    intro j hj p
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hj
    have hm: (fun q=>R.U i p q)∈H:=hG i hi p
    have hm':c i • (fun q=>R.U i p q)∈H:=H.smul_mem _ hm
    have he: c i • (fun q=>R.U i p q)=(fun q=>T.U i.val p q):=by
      funext q
      change c i*((c i)⁻¹*T.U i.val p q)=T.U i.val p q
      rw [← mul_assoc,mul_inv_cancel₀ (hc i),one_mul]
    rwa [he] at hm'
  have h8:=sharp_plane8 h.reverse.rotate.rotate (by simp) (by simp) (by simp) hI H (normal_perp_dim_two t ht) J0 hp
  simpa [J0] using h8

theorem stationary_saving_common_column_count
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L))
    (hRdef:R=(T.onFinset (Finset.univ\L)).rescaleU c)
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (hR:R.RestrictedExact (normalTests N))
    (eta:Fin 3→K) (F:StationarySavingFamily R N eta J)
    (t:Fin 3→K) (ht:t≠0) (S:Finset J)
    (hS:∀ j∈S,(F.G j).card=2∧N⊓stationaryRowBank (F.r j)=K∙(Matrix.vecMulVec t (F.r j))):S.card≤4 := by
  classical
  subst R
  let R:=(T.onFinset (Finset.univ\L)).rescaleU c
  let G:=S.biUnion F.G
  have hCard:G.card=2*S.card:=by
    unfold G
    rw [Finset.card_biUnion (fun i hi j hj hne=>F.disjoint hne)]
    rw [Finset.sum_congr rfl (fun j hj=>(hS j hj).1)]
    simp [mul_comm]
  have hBank(i:residualLabels L) (hi:i∈G):R.U i∈rowOnlyBank (P:=Fin 3) (dotLin t).ker:=by
    obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hi
    have hSup:∀ k∉F.G j,R.gamma (Matrix.vecMulVec (F.a j) (F.r j)) k=0:=by
      intro k hk
      by_contra hn
      exact hk (by rw [F.support];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact normal_saving_U_in_plane hR t (F.r j) (F.a j) ht (F.r_nonzero j) (F.a_nonzero j)
      (hS j hj).2 (F.G j) (by rw [(hS j hj).1]) hSup i hij
  have h8:=original_U_rowplane_residual_capacity h hI L c hc R rfl t ht G hBank
  omega

#print axioms stationary_saving_common_column_count
end M3Foundation
