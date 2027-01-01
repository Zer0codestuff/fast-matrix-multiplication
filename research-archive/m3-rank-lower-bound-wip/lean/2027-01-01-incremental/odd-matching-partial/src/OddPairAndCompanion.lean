import OddTwoFullExterior
import PairBankRebase

/-! Plane8 stationary alternatives with a two-label group, or a full
three-dimensional selector group. Both use literal, not rebased-away,
physical plane capacities. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace StationaryEightData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {I₀:Finset (Fin 21)}
variable (D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀))

theorem group_mass666 (l:K):Module.finrank K (activeU T (D.group l))+D.n l=(D.group l).card:=
  stationary_group_mass T r _ D.u D.τ l D.uNZ D.weightEq (fun z hz=>D.codeClosed l z hz)

theorem plane8_pair_impossible666 (h:T.BrentExact) (hr:r≠0)
    (h8:I₀.card=8) (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (l:K) (hl:l∈D.tags) (h1:D.n l=1) (h2:(D.group l).card=2):False:=by
  classical
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp h2
  have hmass:=D.group_mass666 l
  rw [h1,h2] at hmass
  have hu:Module.finrank K (activeU T {i,j})=1:=by rw [←he];omega
  have hnU (k:Fin 21):T.U k≠0:=minimal_U_nonzero (exact_minimal21 h (by simp)) k
  have hiG:i∈D.group l:=by rw [he];simp
  have hjG:j∈D.group l:=by rw [he];simp
  have hiJ:=groupLabels_subset _ D.τ l hiG
  have hjJ:=groupLabels_subset _ D.τ l hjG
  have hspan:activeU T {i,j}=K∙T.U i:=by
    apply (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T _ i (by simp))) _).symm
    rw [hu,finrank_span_singleton (hnU i)]
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp
    (show T.U j∈K∙T.U i by rw [←hspan];exact activeU_mem T _ j (by simp))
  have hd0:d≠0:=by intro he;apply hnU j;rw [←hd,he,zero_smul]
  obtain ⟨w,hw,hLine⟩:=D.groupLine l hl
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hLine i hiG)
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hLine j hjG)
  have hb0:b≠0:=by intro he;apply hn j hjJ;rw [←hb,he,zero_smul]
  let lam:K:= -c/b
  have hker:Module.finrank K (dotLin r).ker=2:=by
    have he:=nonzeroForm_ker_finrank (dotLin r) (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    omega
  let S:Tape:=⟨T.U,T.V,fun _=>T.W i+lam•T.W j⟩
  have hcomb:T.W i+lam•T.W j∈columnBank (dotLin r).ker:=by
    apply (wRow_eq_zero_iff S r i).mp
    change Matrix.vecMul r (T.W i+lam•T.W j)=0
    rw [Matrix.vecMul_add,Matrix.vecMul_smul]
    change wRow T r i+lam•wRow T r j=0
    rw [←hc,←hb,smul_smul,←add_smul]
    have he:c+lam*b=0:=by dsimp [lam];field_simp [hb0] <;> ring
    rw [he,zero_smul]
  exact pair_bank_rebase_contradiction h.rotate.rotate (columnBank (dotLin r).ker) 8
    (fun T' ht G hmem=>exact_plane_capacity8 ht (by simp) _ hker G hmem)
    I₀ h8 (fun k hk=>(wRow_eq_zero_iff T r k).mp (hplane k hk))
    i j hij (fun hm=>hn i hiJ ((wRow_eq_zero_iff T r i).mpr hm)) d lam hd0 hd.symm hcomb

/-- A rank-two five-label group supplies an actual saturated companion
U plane; all labels in the original interior remain outside it. -/
theorem plane8_full_group_companion666 (h:T.BrentExact) (hr:r≠0)
    (h8:I₀.card=8) (hplane:∀i∈I₀,wRow T r i=0)
    (l:K) (hl:l∈D.tags) (h2:D.n l=2) (h5:(D.group l).card=5):
    ∃w:Fin 3→K,w≠0∧(∀i∈D.group l,wRow T r i∈K∙w)∧
      ∃H:Finset (Fin 21),H.card=8∧Disjoint H I₀∧∀i∈H,wRow T.rotate w i=0:=by
  classical
  let J:=Finset.univ\I₀
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hJc:J.card=13:=by simp [J,Finset.card_sdiff,h8]
  have hmass:=D.group_mass666 l
  rw [h2,h5] at hmass
  have hd:Module.finrank K (activeU T (D.group l))=3:=by omega
  have hsec:Module.finrank K (alphaSection T J D.τ l)=3:=by
    rw [alphaSection_rank h r hr J hzero D.τ l (fun z hz=>D.relClosed l z hz)]
    exact hd
  obtain ⟨w,hw,hLine⟩:=D.groupLine l hl
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
  have hfull:=alphaSection_full_rowbank h r s0 hs0 J hzero (by simp) D.τ l w hw hLine hsec
  let H:=J\D.group l
  have hH:H.card=8:=by
    change (J\groupLabels J D.τ l).card=8
    rw [Finset.card_sdiff_of_subset (groupLabels_subset J D.τ l),hJc]
    change (13-(D.group l).card)=8
    omega
  refine ⟨w,hw,hLine,H,hH,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hj hi
    exact (Finset.mem_sdiff.mp ((Finset.mem_sdiff.mp hj).1)).2 hi
  · intro j hj
    let k:{i // i∈J}:=⟨j,(Finset.mem_sdiff.mp hj).1⟩
    have hh:=alphaSection_companion_plane T J D.τ l w hfull k
      (fun he=>(Finset.mem_sdiff.mp hj).2 ((groupLabels_mem_iff J D.τ l k).mpr he))
    exact (wRow_eq_zero_iff T.rotate w j).mpr hh

end StationaryEightData

#print axioms StationaryEightData.group_mass666
#print axioms StationaryEightData.plane8_pair_impossible666
#print axioms StationaryEightData.plane8_full_group_companion666
end M3Odd222
