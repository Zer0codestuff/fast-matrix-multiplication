import OddMixedExtras
import OddPlaneSevenData
import FullPointFiveCapacity
import NativeProjectionMinimum
import Foundation

/-! Eight-label deletion guard for the old-axis plane-seven proof.
Only two independent quotient pivots are necessary. Their deletion
leaves eleven unchanged literal U factors, already too many for a
physical plane. No stronger conclusion about all thirteen is needed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1000000 in
theorem eight_label_double_delete666 {T:Tape} (h:T.BrentExact) (r:V) (hr:r≠0)
    (L:Finset (Fin 21)) (h8:L.card=8)
    (h2:Module.finrank K (exteriorBeta T r L).range≤2)
    (i j:Fin 21) (hi:i∉L) (hj:j∉L) (hij:i≠j)
    (hLI:LinearIndependent K (![wRow T r i,wRow T r j]:Fin 2→V)):False:=by
  classical
  let N:=rowOnlyBank (K∙r)⊔activeV T L
  have hN:=exterior_beta_rank_rowbank T r hr L
  change Module.finrank K N=Fintype.card (Fin 3)+_ at hN
  rw [Fintype.card_fin] at hN
  have hN5:Module.finrank K N≤5:=by omega
  let E:=N.dualAnnihilator.comap
    (traceLinearMap : M→ₗ[K] Module.Dual K M)
  have hemap:E.map traceLinearMap=N.dualAnnihilator:=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective];exact le_top)
  have hedim:=(Submodule.equivMapOfInjective traceLinearMap
    (show Function.Injective (traceLinearMap : M→ₗ[K] Module.Dual K M) from tracePairLin_injective) E).finrank_eq
  rw [hemap] at hedim
  have hdim:=Subspace.finrank_add_finrank_dualAnnihilator_eq N
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hdim
  have hE4:4≤Module.finrank K E:=by omega
  obtain ⟨v,hv⟩ : ∃ v:Fin 4→E,LinearIndependent K v:=exists_linearIndependent_of_le_finrank hE4
  let E0:=(Submodule.span K (Set.range v)).map E.subtype
  have hE0:Module.finrank K E0=4:=by
    rw [←(Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hE0E:E0≤E:=by rintro B ⟨x,hx,rfl⟩;exact x.property
  have hplane(B:M) (hB:B∈E0):leftApply r B=0:=by
    apply (leftApply_zero_iff_ann_rowBank r B).mpr
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro V' hV'
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hB) _ ((show rowOnlyBank (K∙r)≤N from le_sup_left) hV')
  let G:=Finset.univ\L
  have hG:supported T.rotate.rotate G E0:=by
    intro B hB k hk
    have hkL:k∈L:=by simpa [G] using hk
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hB) _
      ((show activeV T L≤N from le_sup_right) (Submodule.subset_span ⟨⟨k,hkL⟩,rfl⟩))
  have hiG:i∈G:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
  have hjG:j∈G:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
  let w:Fin 2→M:=![T.W i,T.W j]
  have hLI':LinearIndependent K (fun a:Fin 2=>leftApply r (w a)):=by
    convert hLI using 1
    funext a
    fin_cases a <;> simp [w,leftApply_eq_vecMul,wRow]
  obtain ⟨F,hF⟩:=M3Foundation.linear_interpolate hLI' w
  have hFi:F (leftApply r (T.W i))=T.W i:=hF 0
  have hFj:F (leftApply r (T.W j))=T.W j:=hF 1
  obtain ⟨T',hT',hE',hU⟩:=graphWDeletion_native_test h r F G {i,j} E0 hG hplane (by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hFi
    · have he:k=j:=Finset.mem_singleton.mp hk
      subst k
      exact hFj)
  let G':=(G\{i,j}).map (Function.Embedding.inl : Fin 21↪Sum (Fin 21) (Fin 3×Fin 3))
  have hG13:G.card=13:=by simp [G,Finset.card_sdiff,h8]
  have hDsub:({i,j}:Finset (Fin 21))⊆G:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hiG
    · exact (Finset.mem_singleton.mp hk).symm ▸ hjG
  have hD2:({i,j}:Finset (Fin 21)).card=2:=by simp [hij]
  have hcard:G'.card=11:=by
    rw [Finset.card_map,Finset.card_sdiff_of_subset hDsub,hD2,hG13]
  let tr: M→ₗ[K] M:=(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E':=E0.map tr
  have hE'd:Module.finrank K E0=Module.finrank K E':=
    (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E0).finrank_eq
  have hE'4:Module.finrank K E'=4:=by omega
  let T'':=T'.rotate.rotate.reverse.rotate
  have hT'':T''.BrentExact:=hT'.rotate.rotate.reverse.rotate
  have hE'':supported T'' G' E':=by
    rintro B ⟨C,hC,rfl⟩ k hk
    change T'.rotate.rotate.reverse.rotate.gamma C.transpose k=0
    rw [transpose_gamma]
    exact hE' C hC k hk
  let H:=colAggregate E'
  have hHmax:Module.finrank K H≤3:=by
    have hh:=Submodule.finrank_le H
    simpa using hh
  have hHnot:Module.finrank K H≠3:=by
    intro he
    have hh:=native_four_strict_colaggregate hT'' (by simp) (by simp) (by simp) G' E' hE'' hE'4 he
    omega
  have hHmin:2≤Module.finrank K H:=by
    have hh:=Submodule.finrank_mono (show E'≤columnBank (Q:=Fin 3) H from fun C hC s=>
      Submodule.subset_span ⟨C,hC,s,rfl⟩)
    rw [columnBank_finrank,Fintype.card_fin,hE'4] at hh
    omega
  have hH2:Module.finrank K H=2:=by omega
  have hnewplane:∀k∈G',T''.U k∈columnBank H:=by
    intro k hk p
    by_contra! hnot
    obtain ⟨f,hfn,hf⟩:=Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨a,ha⟩:=dotLin_surjective f
    have htest:∀ C∈E',leftApply a C=0:=by
      intro C hC
      funext s
      have hh:(fun k=>C k s)∈H:=Submodule.subset_span ⟨C,hC,s,rfl⟩
      have hz:=LinearMap.mem_ker.mp (hf hh)
      rw [←ha] at hz
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hz
    have hz:=native_four_U_annihilator hT'' (by simp) (by simp) (by simp) G' hcard E' hE'' hE'4 a htest k hk
    have hh:=congrFun hz p
    apply hfn
    rw [←ha]
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hh
  have hold:∀k∈G\{i,j},T.reverse.rotate.rotate.U k∈columnBank H:=by
    intro k hk
    have hk':Sum.inl k∈G':=Finset.mem_map.mpr ⟨k,hk,rfl⟩
    have hh:=hnewplane (Sum.inl k) hk'
    change (T'.U (Sum.inl k)).transpose∈columnBank H at hh
    rw [hU k] at hh
    exact hh
  have h8':=(exact_plane_capacity8 h.reverse.rotate.rotate (by simp)) H hH2 (G\{i,j}) hold
  have hh:(G\{i,j}).card=11:=by simpa [G'] using hcard
  omega

#print axioms eight_label_double_delete666
end M3Odd222
