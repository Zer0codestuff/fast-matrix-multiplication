import OddPairAndCompanion
import WeakPointCap

/-! Two-dimensional stationary dual sections inside a full physical
rowpoint bank determine a unique normal line in the other physical
space. Every original exterior factor from another group satisfies
the resulting literal row constraint. Used in both plane8 and plane7
frame terminals; no stronger ordinary span capacity is assumed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem rowpoint_outer_range666 (w:V) (hw:w≠0):
    (outerRightLin (P:=Fin 3) w).range=rowOnlyBank (K∙w):=by
  let f:=outerRightLin (P:=Fin 3) w
  have hsub:f.range≤rowOnlyBank (K∙w):=by
    rintro A ⟨q,rfl⟩
    intro j
    exact Submodule.smul_mem _ (q j) (Submodule.mem_span_singleton_self w)
  apply Submodule.eq_of_le_of_finrank_le hsub
  have hd:Module.finrank K f.range=3:=by
    have he:=(LinearEquiv.ofInjective f (outerRightLin_injective w hw)).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    exact he.symm
  rw [rowOnlyBank_finrank,finrank_span_singleton hw,Fintype.card_fin,mul_one,hd]

theorem rowpoint_section_normal666 (w:V) (hw:w≠0)
    (E:Submodule K M) (hE:E≤rowOnlyBank (K∙w)) (h2:Module.finrank K E=2):
    ∃b:V,b≠0∧(laneAnnihilator (E.comap (outerRightLin (P:=Fin 3) w)))=K∙b∧
      E=((dotLin b).ker).map (outerRightLin (P:=Fin 3) w):=by
  classical
  let f:=outerRightLin (P:=Fin 3) w
  let Q:=E.comap f
  have he:Q.map f=E:=Submodule.map_comap_eq_self (by rw [rowpoint_outer_range666 w hw];exact hE)
  have hQ:Module.finrank K Q=2:=by
    have hh:=(Submodule.equivMapOfInjective f (outerRightLin_injective w hw) Q).finrank_eq
    rw [he,h2] at hh
    exact hh
  have hN:=laneAnnihilator_finrank Q
  rw [hQ,Fintype.card_fin] at hN
  have hN1:Module.finrank K (laneAnnihilator Q)=1:=by omega
  have hne:laneAnnihilator Q≠⊥:=fun h=>by rw [h,finrank_bot] at hN1;omega
  obtain ⟨b,hb,hb0⟩:=(Submodule.ne_bot_iff _).mp hne
  have hspan:laneAnnihilator Q=K∙b:=by
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hb) _).symm
    rw [hN1,finrank_span_singleton hb0]
  have hQker:Q≤(dotLin b).ker:=by
    intro q hq
    exact LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp hb q hq)
  have hdim:=nonzeroForm_ker_finrank (dotLin b) (fun hz=>hb0 (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hQeq:Q=(dotLin b).ker:=Submodule.eq_of_le_of_finrank_le hQker (by rw [hQ];omega)
  refine ⟨b,hb0,hspan,?_⟩
  rw [←hQeq]
  exact he.symm

/-- The selected plane normal gives an actual projected row line
through the annihilation conditions on all other literal labels. -/
theorem section_outside_row_line666
    {T:Tape} (J:Finset (Fin 21)) (τ:{i // i∈J}→K) (l:K) (w b:V)
    (hN:laneAnnihilator ((alphaSection T J τ l).comap (outerRightLin (P:=Fin 3) w))=K∙b)
    (i:{i // i∈J}) (hi:τ i≠l):Matrix.vecMul w (T.U i.val)∈K∙b:=by
  rw [←hN]
  change dotLin (Matrix.vecMul w (T.U i.val))∈((alphaSection T J τ l).comap (outerRightLin (P:=Fin 3) w)).dualAnnihilator
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro q hq
  have hA:Matrix.vecMulVec q w∈alphaSection T J τ l:=hq
  have hh:=hA i hi
  change T.alpha (Matrix.vecMulVec q w) i.val=0 at hh
  change T.rotate.gamma (Matrix.vecMulVec q w) i.val=0 at hh
  rw [gamma_outer_wRow] at hh
  exact hh

theorem stationary_plane_section666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    (D:StationaryEightData T r (Finset.univ\I₀)) (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0)
    (l:K) (hl:l∈D.tags) (h1:D.n l=1) (hm:(D.group l).card=3):
    ∃w b:V,w≠0∧b≠0∧
      (∀i∈D.group l,wRow T r i∈K∙w)∧
      alphaSection T (Finset.univ\I₀) D.τ l=((dotLin b).ker).map (outerRightLin (P:=Fin 3) w)∧
      ∀i:{i // i∈Finset.univ\I₀},D.τ i≠l→Matrix.vecMul w (T.U i.val)∈K∙b:=by
  classical
  let J:=Finset.univ\I₀
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hmass:=D.group_mass666 l
  rw [h1,hm] at hmass
  have hd:Module.finrank K (activeU T (D.group l))=2:=by omega
  have hsec:Module.finrank K (alphaSection T J D.τ l)=2:=by
    rw [alphaSection_rank h r hr J hzero D.τ l (fun z hz=>D.relClosed l z hz)]
    exact hd
  obtain ⟨w,hw,hLine⟩:=D.groupLine l hl
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
  have hsub:=alphaSection_common_row h r s0 hs0 J hzero D.τ l w hLine
  obtain ⟨b,hb,hN,he⟩:=rowpoint_section_normal666 w hw _ hsub hsec
  exact ⟨w,b,hw,hb,hLine,he,fun i hi=>section_outside_row_line666 J D.τ l w b hN i hi⟩

#print axioms rowpoint_outer_range666
#print axioms rowpoint_section_normal666
#print axioms section_outside_row_line666
#print axioms stationary_plane_section666
end M3Odd222
