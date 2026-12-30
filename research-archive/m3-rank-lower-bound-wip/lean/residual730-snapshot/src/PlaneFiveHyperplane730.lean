import PlaneFiveRestriction730
import ExactFiveNonstationary730
/-! Exact-five exterior probe growth: two generic weighted rank-five
codes span the rank-six relation subspace supported off the old triple. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem rank_seven_hyperplane_dim730 {Y:Type*} [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (R:Submodule K Y) (hR:Module.finrank K R=7) (f:Y→ₗ[K] K)
    (hn:∃v∈R,f v≠0):Module.finrank K ↥(R⊓f.ker)=6:=by
  let g:=f.domRestrict R
  have hnon:g≠0:=by
    obtain ⟨v,hv,hnv⟩:=hn
    intro hz
    exact hnv (by have hh:=LinearMap.congr_fun hz ⟨v,hv⟩;exact hh)
  have hg:g.range=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    have hh:1≤Module.finrank K g.range:=by
      obtain ⟨v,hv,hnv⟩:=hn
      have hfv:g ⟨v,hv⟩≠0:=hnv
      have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self g ⟨v,hv⟩))
      rw [finrank_span_singleton hfv] at hh
      exact hh
    have hcap:=Submodule.finrank_le g.range
    rw [Module.finrank_self] at hcap ⊢
    omega
  have hsum:=LinearMap.finrank_range_add_finrank_ker g
  rw [hg,finrank_top,Module.finrank_self,hR] at hsum
  have hker:Module.finrank K g.ker=6:=by omega
  have heq:g.ker.map R.subtype=R⊓f.ker:=by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,LinearMap.mem_ker.mp hv⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨x,hx⟩,hf,rfl⟩
  rw [←heq,←(Submodule.equivMapOfInjective R.subtype Subtype.val_injective g.ker).finrank_eq,hker]

theorem exact_five_probe_growth730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:(Fin 3→K)) (ha:a≠0) (hr:r≠0)
    (I₀ L:Finset (Fin 21)) (h5:I₀.card=5)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hL:activeSlice T (Matrix.vecMulVec a r)=L) (h3:L.card=3) (hLJ:L⊆Finset.univ\I₀)
    (hRank:Module.finrank K (exteriorBeta T r (Finset.univ\I₀)).range=5)
    (X:Fin 21) (hX:X∈L) (hXJ:X∈Finset.univ\I₀)
    (hNoSel:∀q p:(Fin 3→K),q≠0→p≠0→T.alpha (Matrix.vecMulVec q p) X=1→
      (∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0)→False)
    (hzero:∀v∈exteriorRelations T (Finset.univ\I₀),∀j:{i // i∈Finset.univ\I₀},j.val∈L→j.val≠X→v j=0):
    let G:=(Finset.univ\I₀)\L
    ∃x y:(Fin 3→K),
      let u:{i // i∈G}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
      let v:{i // i∈G}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
      (∀i,u i≠0)∧(∀i,v i≠0)∧
      (∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j)∧
      Module.finrank K (exteriorBeta T r G).range=5∧
      Module.finrank K (exteriorRelations T G)=6∧
      probeCode T r G x⊔probeCode T r G y=exteriorRelations T G:=by
  classical
  let J:=Finset.univ\I₀
  let G:=J\L
  let jX:{i // i∈J}:=⟨X,hXJ⟩
  let f:({i // i∈J}→K)→ₗ[K] K:=LinearMap.proj jX
  let R:=exteriorRelations T J
  let E:=R⊓f.ker
  have hz:∀i∉J,wRow T r i=0:=by
    intro i hi;apply hplane
    by_contra hn;exact hi (by simp [J,hn])
  have hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    exact rankOne_support3_transpose_bank h a r ha hr (by simp) (by rwa [hL]) i (by rwa [hL])
  have hR:Module.finrank K R=7:=by
    have hh:=exteriorRelations_finrank h r hr J hz
    have hJ:J.card=16:=by simp [J,Finset.card_sdiff,h5]
    change Module.finrank K R+3*3=J.card at hh
    omega
  have hnon:∃v∈R,f v≠0:=by
    by_contra hn
    push_neg at hn
    obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
    obtain ⟨q,hq,hp,hα,hs⟩:=exterior_physical_selector h r s0 hs0 J hz jX hn
    exact hNoSel q (wRow T r X) hq hp hα
      (fun i hi hne=>hs ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩ (fun he=>hne (congrArg Subtype.val he)))
  have he6:=rank_seven_hyperplane_dim730 R hR f hnon
  obtain ⟨x,y,hx,hy,hsep⟩:=exists_separated_probe_rows T r J hn
  let A:=probeCode T r J x
  let B:=probeCode T r J y
  have hA:=probeCode_finrank T r J x (fun i hi=>hx ⟨i,hi⟩)
  have hB:=probeCode_finrank T r J y (fun i hi=>hy ⟨i,hi⟩)
  rw [hRank] at hA hB
  have hA' (z:(Fin 3→K)):probeCode T r J z≤E:=by
    intro w hw
    refine ⟨probeCode_le_relations h r J hz z hw,?_⟩
    obtain ⟨u,hu,rfl⟩:=hw
    change T.gamma (Matrix.vecMulVec z r) X*u jX=0
    rw [code_zero_on_station T r J L hrow u hu jX hX,mul_zero]
  have hne:A≠B:=fun he=>exact_five_stationarity_impossible730 h a r ha hr (by rwa [hL]) I₀ h5 hplane hn hRank x y ⟨hx,hy,hsep,he⟩
  have hAB:A⊔B=E:=probe_union_rank730 E A B (hA' x) (hA' y) he6 hA hB hne
  have hE (v:{i // i∈J}→K):v∈E↔v∈R∧∀i:{i // i∈J},i.val∉G→v i=0:=by
    constructor
    · intro hv
      refine ⟨hv.1,?_⟩
      intro i hi
      have hiL:i.val∈L:=by by_contra hnot;exact hi (Finset.mem_sdiff.mpr ⟨i.property,hnot⟩)
      by_cases he:i.val=X
      · have he':i=jX:=Subtype.ext he
        rw [he']
        exact LinearMap.mem_ker.mp hv.2
      · exact hzero v hv.1 i hiL he
    · rintro ⟨hv,hn⟩
      exact ⟨hv,LinearMap.mem_ker.mpr (hn jX (fun hj=>(Finset.mem_sdiff.mp hj).2 hX))⟩
  let hG:G⊆J:=Finset.sdiff_subset
  have hres:=restrict_relation_zero730 T J G hG E hE
  have h6':Module.finrank K (exteriorRelations T G)=6:=by
    rw [←hres,restrict_zero_rank730 J G hG E (fun v hv=>((hE v).mp hv).2)]
    exact he6
  have hsum:probeCode T r G x⊔probeCode T r G y=exteriorRelations T G:=by
    rw [←hres,←hAB,Submodule.map_sup,restrict_probe_code730,restrict_probe_code730]
  have hA5:Module.finrank K (probeCode T r G x)=5:=by
    rw [←restrict_probe_code730 T r x J G hG]
    change Module.finrank K (A.map (restrictWord J G hG))=5
    rw [restrict_zero_rank730 J G hG A (fun v hv=>((hE v).mp (hA' x hv)).2)]
    exact hA
  have hR5:Module.finrank K (exteriorBeta T r G).range=5:=
    (probeCode_finrank T r G x (fun j hj=>hx ⟨j,hG hj⟩)).symm.trans hA5
  exact ⟨x,y,fun i=>hx ⟨i.val,hG i.property⟩,fun i=>hy ⟨i.val,hG i.property⟩,
    fun i j he=>hsep ⟨i.val,hG i.property⟩ ⟨j.val,hG j.property⟩ he,hR5,h6',hsum⟩

#print axioms rank_seven_hyperplane_dim730
#print axioms exact_five_probe_growth730
end M3Low223
