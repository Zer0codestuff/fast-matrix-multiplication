import SaturatedTraceAnn
import SaturatedResponse
import SplitProportionalGroup
import SplitCommonColumn
import MatrixLLD
import StrongPointcap
import WeakPlane
import MMRank.GenericMatrixDirections
import MMRank.PhysicalConductor
/-! Exclusion of first-conductor physical dimension six on the normalized
generic locus, using the direct split-permutation compression proof. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.e_le_five_generic
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (eta : Fin 3 → K) (heta : eta ≠ 0) (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : Fin 3 → K, u ≠ 0 → ∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (hgen : MMRank.MatrixDirectionGeneric T.U eta)
    (havoid : ∀ i, (T.V i).rank < 3 → eta ∉ (T.V i).mulVecLin.range) :
    Module.finrank K (T.conductorE eta) ≤ 5 := by
  classical
  have hbound := h.physical_bound eta heta
  simp only [Fintype.card_fin,hI] at hbound
  by_contra! hn
  have he : Module.finrank K (T.conductorE eta) = 6 := by omega
  have hcard : Fintype.card I = Fintype.card (Fin 3) * Fintype.card (Fin 3) +
      (Fintype.card (Fin 3) - 1) * Module.finrank K (T.conductorE eta) := by
    simp [hI,he]
  let L := traceAnnihilator (T.physicalE eta)
  obtain ⟨hL,hfree⟩ := h.e6_traceAnnihilator_rankonefree (by simp) (by simp) (by simp)
    hI eta heta he hnz
  let G := Finset.univ.filter (fun i => 2 ≤ (T.V i).rank)
  have hlow (i : I) (hi : i∉G) : (T.V i).rank ≤ 1 := by
    have hh : ¬ 2 ≤ (T.V i).rank := by simpa [G] using hi
    omega
  have split := h.split_rank_bound
  simp only [Fintype.card_fin] at split
  have hG0 : G.Nonempty := by
    by_contra hnG
    have hle : (∑ i, (T.V i).rank) ≤ ∑ _i : I, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hlow i (fun hg => hnG ⟨i,hg⟩)
    simp [hI] at hle
    omega
  obtain ⟨i₀,hi₀⟩ := hG0
  let a := (T.U i₀).mulVec eta
  have hnonzero (i : I) : (T.U i).mulVec eta ≠ 0 := by
    obtain ⟨u,hu⟩ := h1
    intro hz
    have hh := congrFun hu i
    change T.maskLin eta u i = 1 at hh
    rw [T.maskLin_dot,hz,dotProduct_zero] at hh
    exact zero_ne_one hh
  have ha : a≠0 := hnonzero i₀
  have hsmall (i : I) (hi : i∈G) :
      Module.finrank K (evalOn L ((T.U i).mulVec eta)).range ≤ 1 :=
    evalOn_high_rank_of_saturation h (by simp) eta heta hcard i
      ((Finset.mem_filter.mp hi).2) (havoid i)
  have hline (i : I) (hi : i∈G) : (T.U i).mulVec eta ∈ K ∙ a :=
    exceptional_direction_unique L hL (by simp) hfree a ((T.U i).mulVec eta)
      ha (hsmall i₀ hi₀) (hsmall i hi)
  have hlowU : ∀ i∈G, (T.U i).rank ≤ 1 := by
    intro i hi
    by_contra! hhigh
    have hprop (j : I) (hj : j∈G) : ∃ c : K, T.U j = c • T.U i := by
      obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp (hline i hi)
      obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp (hline j hj)
      apply matrix_proportional_of_pointwise_cross _ _ (by omega)
      apply hgen i j
      intro p r
      rw [← hu, ← hv]
      simp [Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
    have hh := h.split_proportional_group_bound G (T.U i) hprop hlow
    simp only [Fintype.card_fin,hI] at hh
    omega
  have hmin := h.isMinimal_of_card_eq21 hI
  have hU (i : I) : T.U i ≠ 0 := by
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  have hV (i : I) : T.V i ≠ 0 := by
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  have hcommon (i : I) (hi : i∈G) : ∃ b : Fin 3 → K, T.U i = Matrix.vecMulVec a b := by
    obtain ⟨v,b,hv,hb,hu⟩ := exists_nonzero_outer_of_rank_le_one (T.U i) (hU i) (hlowU i hi)
    have huv : (T.U i).mulVec eta = dotProduct b eta • v := by
      rw [hu]
      funext p
      change (∑ q, v p * b q * eta q) = (∑ q, b q * eta q) * v p
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    have hx : dotProduct b eta • v ∈ K ∙ a := by
      rw [← huv]
      exact hline i hi
    have hd : dotProduct b eta ≠ 0 := by
      intro h0
      apply hnonzero i
      rw [huv,h0,zero_smul]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.smul_mem_iff _ hd).mp hx)
    refine ⟨c • b,?_⟩
    rw [hu,← hc]
    ext p q
    simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
  have hpoint : colPoint T a G := by
    intro i hi q
    obtain ⟨b,hb⟩ := hcommon i hi
    exact ⟨b q,fun p => by simp [hb,Matrix.vecMulVec_apply,mul_comm]⟩
  have hG3 := strong_point3 h (by omega) a ha G hpoint
  have hrank : (∑ i, (T.V i).rank) ≤ 21 + 2*G.card := by
    have hle : (∑ i, (T.V i).rank) ≤ ∑ i, (1 + if i∈G then 2 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hg : i∈G
      · simp only [hg,ite_true]
        exact (T.V i).rank_le_card_width.trans (by simp)
      · simp only [hg,ite_false,add_zero]
        exact hlow i hg
    have hfilter : (Finset.univ.filter fun i : I => i∈G) = G := by
      ext j
      simp
    have hcount : (∑ i : I, (if i∈G then 2 else 0 : ℕ)) = 2*G.card := by
      rw [← Finset.sum_filter,hfilter]
      simp [mul_comm]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcount,hI] at hle
    simpa using hle
  have hGexact : G.card = 3 := by omega
  have hW := h.common_column_three_W_plane (by simp) (by simp) (by simp) hI G hGexact
    a hcommon hlow (fun i _ => hU i) (fun i _ => hV i)
  let H := MMRank.coordinateHyperplane a
  have hH : Module.finrank K H = 2 := by
    have hh := MMRank.finrank_coordinateHyperplane_add_one a ha
    simp only [Fintype.card_fin] at hh
    change Module.finrank K (MMRank.coordinateHyperplane a) = 2
    omega
  have hplane : planeGroup T.reverse H Gᶜ := by
    intro i hi s
    have hn : i∉G := by simpa using hi
    change dotProduct a (fun p => T.W i s p) = 0
    rw [dotProduct_comm]
    exact congrFun (hW i hn) s
  have hcap := weak_plane9 h.reverse (by simp) (by simp) (by simp) (by omega) H hH Gᶜ hplane
  rw [Finset.card_compl,hI,hGexact] at hcap
  omega

#print axioms MatrixTape.BrentExact.e_le_five_generic
end M3Foundation
