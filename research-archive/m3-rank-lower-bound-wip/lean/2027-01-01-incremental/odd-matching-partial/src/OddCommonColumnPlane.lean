import OddPhysicalFullPoint
import DummyAxisChoice730
import NativeFourFull
import DoublePlaneGlobal

/-! Union of two native common-column rank-one tests on eight labels,
with at most five-dimensional literal U span, forces the entire
literal V bank to be the native two-row physical plane. This is the
plane8/7 frame double-outsider guard; no arbitrary span4 bound. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem rowpoint_native_in_V666 {T:Tape} (h:T.BrentExact) (a r:V) (ha:a≠0)
    (G:Finset (Fin 21)) (hsub:activeSlice T (Matrix.vecMulVec a r)⊆G):
    rowOnlyBank (K∙r)≤activeV T G:=by
  classical
  intro X hM
  have hpt:pointBank r≤activeU T.reverse.rotate (activeSlice T.reverse.rotate (Matrix.vecMulVec r a)):=
    pointBank_le_activeU h.reverse.rotate r a ha
  rw [activeSlice_reverse_rotate_outer] at hpt
  have hM':X.transpose∈pointBank r:=hM
  have hU':X.transpose∈activeU T.reverse.rotate G:=by
    apply (show activeU T.reverse.rotate (activeSlice T (Matrix.vecMulVec a r))≤activeU T.reverse.rotate G from by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact activeU_mem T.reverse.rotate G _ (hsub i.property))
    exact hpt hM'
  rw [activeU_reverse_rotate] at hU'
  obtain ⟨N,hN,he⟩:=Submodule.mem_map.mp hU'
  have he':N.transpose=X.transpose:=he
  exact Matrix.transpose_injective he' ▸ hN

theorem common_col_union_rowbank666 {T:Tape} (h:T.BrentExact) (a r s:V) (ha:a≠0)
    (G:Finset (Fin 21))
    (hG:G=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s)):
    rowOnlyBank (Submodule.span K ({r,s}:Set V))≤activeV T G:=by
  classical
  have hr:=rowpoint_native_in_V666 h a r ha G (by rw [hG];exact Finset.subset_union_left)
  have hs:=rowpoint_native_in_V666 h a s ha G (by rw [hG];exact Finset.subset_union_right)
  intro X hM
  have he (p:Fin 3):∃c d:K,c•r+d•s=(fun j=>X p j):=Submodule.mem_span_pair.mp (hM p)
  choose c d hcd using he
  have hMr:Matrix.vecMulVec c r∈rowOnlyBank (K∙r):=by
    intro p;exact Submodule.smul_mem _ (c p) (Submodule.mem_span_singleton_self r)
  have hMs:Matrix.vecMulVec d s∈rowOnlyBank (K∙s):=by
    intro p;exact Submodule.smul_mem _ (d p) (Submodule.mem_span_singleton_self s)
  have hsum:Matrix.vecMulVec c r+Matrix.vecMulVec d s=X:=by
    ext p q
    exact congrFun (hcd p) q
  rw [←hsum]
  exact Submodule.add_mem _ (hr hMr) (hs hMs)

set_option maxHeartbeats 800000 in
theorem common_col_union_rank_syl666 {T:Tape} (h:T.BrentExact) (a r s:V) (ha:a≠0)
    (G:Finset (Fin 21)) (hG:G=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s))
    (hpos:G.Nonempty):
    Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3:=by
  classical
  let E:Submodule K M:=(Submodule.span K ({r,s}:Set V)).map (outerLeftLin a)
  have hE:supported T G E:=by
    rintro C ⟨v,hv,rfl⟩ i hi
    obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp hv
    have hr:T.gamma (Matrix.vecMulVec a r) i=0:=by
      have he:i∉activeSlice T (Matrix.vecMulVec a r):=fun he=>hi (hG.symm ▸ Finset.mem_union_left _ he)
      simpa [activeSlice] using he
    have hs:T.gamma (Matrix.vecMulVec a s) i=0:=by
      have he:i∉activeSlice T (Matrix.vecMulVec a s):=fun he=>hi (hG.symm ▸ Finset.mem_union_right _ he)
      simpa [activeSlice] using he
    rw [←hcd, map_add,map_smul,map_smul,←T.gammaLin_apply,map_add,map_smul,map_smul]
    change c*T.gamma (Matrix.vecMulVec a r) i+d*T.gamma (Matrix.vecMulVec a s) i=0
    simp [hr,hs]
  have hCr:Matrix.vecMulVec a r∈E:=⟨r,Submodule.subset_span (by simp),rfl⟩
  have hCs:Matrix.vecMulVec a s∈E:=⟨s,Submodule.subset_span (by simp),rfl⟩
  have hform:∀i∈G,coeffForm T E i≠0:=by
    intro i hi he
    rw [hG] at hi
    rcases Finset.mem_union.mp hi with hir|his
    · have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hir
      exact hγ (by
        have hh:=LinearMap.congr_fun he ⟨Matrix.vecMulVec a r,hCr⟩
        exact hh)
    · have hγ:T.gamma (Matrix.vecMulVec a s) i≠0:=by simpa [activeSlice] using his
      exact hγ (by
        have hh:=LinearMap.congr_fun he ⟨Matrix.vecMulVec a s,hCs⟩
        exact hh)
  obtain ⟨C,hC⟩:=generic_coeff_nonzero T G E hform
  have hact:activeSlice T C.val=G:=by
    ext i
    constructor
    · intro hi
      exact activeSlice_subset G hE C.property hi
    · intro hi
      have hh:T.gamma C.val i≠0:=hC i hi
      simpa [activeSlice] using hh
  obtain ⟨v,hv,he⟩:=C.property
  have hCa:C.val=Matrix.vecMulVec a v:=he.symm
  have hv0:v≠0:=by
    intro he
    obtain ⟨i,hi⟩:=hpos
    have hh:T.gamma C.val i≠0:=hC i hi
    exact hh (by rw [hCa,he,Matrix.vecMulVec_zero,←T.gammaLin_apply,map_zero];rfl)
  have hSyl:=native_slice_sylvester h C.val
  rw [hact,hCa,outer_range_eq_point a v hv0,finrank_span_singleton ha,Fintype.card_fin,mul_one] at hSyl
  exact hSyl

theorem common_col_union_rowplane666 {T:Tape} (h:T.BrentExact) (a r s:V) (ha:a≠0)
    (hli:LinearIndependent K (![r,s]:Fin 2→V))
    (G:Finset (Fin 21)) (h8:G.card=8)
    (hG:G=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s))
    (hpoint:pointBank a≤activeU T G):
    activeV T G=rowOnlyBank (Submodule.span K ({r,s}:Set V)):=by
  classical
  have hU5:5≤Module.finrank K (activeU T G):=by
    by_contra! hU
    have hcap:=fullpointU_four666 h a ha (activeU T G) hpoint (by omega) G
      (fun i hi=>activeU_mem T G i hi)
    omega
  have hsyl:=common_col_union_rank_syl666 h a r s ha G hG (Finset.card_pos.mp (by omega))
  have hV6:Module.finrank K (activeV T G)≤6:=by omega
  have hrow:=common_col_union_rowbank666 h a r s ha G hG
  have hdim:Module.finrank K (Submodule.span K ({r,s}:Set V))=2:=by
    rw [←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  apply (Submodule.eq_of_le_of_finrank_le hrow _).symm
  rw [rowOnlyBank_finrank,Fintype.card_fin,hdim]
  exact hV6

#print axioms rowpoint_native_in_V666
#print axioms common_col_union_rowbank666
#print axioms common_col_union_rank_syl666
#print axioms common_col_union_rowplane666
end M3Odd222
