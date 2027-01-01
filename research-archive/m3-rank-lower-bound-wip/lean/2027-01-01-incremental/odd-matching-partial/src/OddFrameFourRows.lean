import OddFrameSelectorPlane
import OddFrameForced
import AtomGeometry

/-! Projective four-row frame arising from the only remaining plane8
count pattern z1. Literal support control and the no-three-common-
annihilator statement are derived before any reciprocal old-label
classification. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

structure FourRows666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    (D:StationaryEightData T r (Finset.univ\I₀)) where
  enum : Fin 4≃{l // l∈D.tags}
  w : Fin 4→V
  b : Fin 4→V
  wNZ : ∀j,w j≠0
  bNZ : ∀j,b j≠0
  groupCard : ∀j,(D.group (enum j).val).card=3
  groupN : ∀j,D.n (enum j).val=1
  rowLine : ∀j i,i∈D.group (enum j).val→wRow T r i∈K∙w j
  selSection : ∀j,alphaSection T (Finset.univ\I₀) D.τ (enum j).val=
    ((dotLin (b j)).ker).map (outerRightLin (P:=Fin 3) (w j))
  outsideLine : ∀j (i:{i // i∈Finset.univ\I₀}),D.τ i≠(enum j).val→
    Matrix.vecMul (w j) (T.U i.val)∈K∙b j

set_option maxHeartbeats 600000 in
theorem four_rows666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    (D:StationaryEightData T r (Finset.univ\I₀)) (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hcard:D.tags.card=4) (hgroups:∀l∈D.tags,D.n l=1∧(D.group l).card=3):
    Nonempty (FourRows666 D):=by
  classical
  let e:Fin 4≃{l // l∈D.tags}:=(Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hsel (j:Fin 4):∃w b:V,w≠0∧b≠0∧
      (∀i∈D.group (e j).val,wRow T r i∈K∙w)∧
      alphaSection T (Finset.univ\I₀) D.τ (e j).val=((dotLin b).ker).map (outerRightLin (P:=Fin 3) w)∧
      ∀i:{i // i∈Finset.univ\I₀},D.τ i≠(e j).val→Matrix.vecMul w (T.U i.val)∈K∙b:=
    stationary_plane_section666 D h hr hplane (e j).val (e j).property
      (hgroups _ (e j).property).1 (hgroups _ (e j).property).2
  choose w b hw hb hLine hSec hOutside using hsel
  exact ⟨⟨e,w,b,hw,hb,fun j=>(hgroups _ (e j).property).2,
    fun j=>(hgroups _ (e j).property).1,hLine,hSec,hOutside⟩⟩

namespace FourRows666

noncomputable def group {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
    (j:Fin 4):Finset (Fin 21):=D.group (F.enum j).val

theorem support_tags666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
    (a:V) (hplane:∀i∈I₀,wRow T r i=0)
    (i:Fin 21) (hi:i∈activeSlice T (Matrix.vecMulVec a r)):
    i∈D.Z∨∃j:Fin 4,i∈F.group j∧dotProduct (F.w j) a≠0:=by
  classical
  let J:=Finset.univ\I₀
  have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
  have hiJ:i∈J:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hi₀
    exact hγ (by rw [gamma_outer_wRow,hplane i hi₀,zero_dotProduct])
  let k:{i // i∈J}:=⟨i,hiJ⟩
  by_cases hk:D.τ k=D.fresh
  · exact Or.inl (D.Ztag ▸ (groupLabels_mem_iff J D.τ D.fresh k).mpr hk)
  · have htag:D.τ k∈D.tags:=Finset.mem_erase.mpr ⟨hk,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨j,hj⟩:=F.enum.surjective ⟨D.τ k,htag⟩
    have he:D.τ k=(F.enum j).val:= (congrArg Subtype.val hj).symm
    have hiG:i∈F.group j:=(groupLabels_mem_iff J D.τ (F.enum j).val k).mpr he
    refine Or.inr ⟨j,hiG,?_⟩
    intro hz
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (F.rowLine j i hiG)
    exact hγ (by rw [gamma_outer_wRow,←hc,smul_dotProduct,hz,smul_zero])

theorem no_three_common_ann666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
    (R:NormalOdd666 K)
    (hT:T=R.T) (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0)
    (hB:∀j,oddSetsB j⊆I₀) (hz:D.Z.card=1)
    (g:Fin 4) (a:V) (ha:a≠0) (hann:∀j,j≠g→dotProduct (F.w j) a=0):False:=by
  subst T
  have hsub:activeSlice R.T (Matrix.vecMulVec a r)⊆F.group g∪D.Z:=by
    intro i hi
    rcases F.support_tags666 a hplane i hi with hz'|⟨j,hj,hn⟩
    · exact Finset.mem_union_right _ hz'
    · have he:j=g:=by by_contra he;exact hn (hann j he)
      exact Finset.mem_union_left _ (he ▸ hj)
  have hcard:=Finset.card_le_card hsub
  have hc:=Finset.card_union_le (F.group g) D.Z
  have hg:(F.group g).card=3:=F.groupCard g
  rw [hg,hz] at hc
  have hlow:=rankOne_support_mass R.exact a r ha hr
  rw [Fintype.card_fin] at hlow
  have hno:=noSupportFour_of_pointCapacity R.exact (by simp)
    (exact_point_capacity3 R.exact (by simp)) (exact_point_capacity3 R.exact.reverse.rotate (by simp))
  have h3:(activeSlice R.T (Matrix.vecMulVec a r)).card=3:=by
    have hne:=hno a r ha hr
    omega
  exact R.oldC_row_excluded r I₀ hB hplane a ha hr h3

end FourRows666

#print axioms four_rows666
#print axioms FourRows666.support_tags666
#print axioms FourRows666.no_three_common_ann666
end M3Odd222
