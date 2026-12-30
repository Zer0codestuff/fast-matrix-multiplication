import PlaneSixPencilExcluded
import StationaryDual
import Chart730Core
/-! Exact-six exterior ranks at one missed actual B station. No
stationary or selectable assumption is made. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem plane_six_projected_rank730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r t b:Fin 3→K) (hr:r≠0) (ht:t≠0) (hb:b≠0)
    (I₀ L:Finset (Fin 21)) (h6:I₀.card=6)
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L)
    (h3:L.card=3) (hsub:L⊆I₀) (hmiss:dotProduct r t=0)
    (hOnly:∀H⊆I₀,CAtom T.rotate.rotate H→H=L):
    Module.finrank K (exteriorBeta T r (Finset.univ\I₀)).range=5:=by
  classical
  let J:=Finset.univ\I₀
  let f:=exteriorBeta T r J
  have hLow:=exterior_beta_rank_lower h (by simp) (by simp) (by simp) r hr J
    (by
      have he:Finset.univ\J=I₀:=by ext i;simp [J]
      rw [he,h6];omega)
  have htB:leftApply r (Matrix.vecMulVec t b)=0:=by
    rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,hmiss,zero_smul]
  let B: (leftApply (Q:=Fin 3) r).ker:=⟨Matrix.vecMulVec t b,LinearMap.mem_ker.mpr htB⟩
  have hBk:B∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    funext j
    have hh:j.val∉L:=fun hm=>(Finset.mem_sdiff.mp j.property).2 (hsub hm)
    rw [←hL] at hh
    change T.beta (Matrix.vecMulVec t b) j=0
    simpa [activeSlice,MatrixTape.beta] using hh
  have hbn:B≠0:=by
    intro hz
    have hh:=congrArg Subtype.val hz
    obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ht
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hb
    have he:=congrFun (congrFun hh i) j
    exact mul_ne_zero hi hj (by simpa [B,Matrix.vecMulVec_apply] using he)
  have hK:1≤Module.finrank K f.ker:=by
    have hle:K∙B≤f.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr hBk
    have hh:=Submodule.finrank_mono hle
    rw [finrank_span_singleton hbn] at hh
    exact hh
  have hdom:=leftApply_ker_finrank (Q:=Fin 3) r hr
  have hsum:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K (leftApply (Q:=Fin 3) r).ker at hsum
  change Module.finrank K (leftApply (Q:=Fin 3) r).ker+3=3*3 at hdom
  by_contra hn
  change Module.finrank K f.range≠5 at hn
  change 4≤Module.finrank K f.range at hLow
  have h4:Module.finrank K f.range=4:=by omega
  exact plane_six_pencil_excluded730 h (by simp) r t b ht hb I₀ L h6 hL h3 hsub hmiss hOnly
    (planeBFamily_dim_two T (by simp) (by simp) r hr I₀ h4)

theorem plane_six_relations_rank730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:Fin 3→K) (hr:r≠0) (I₀:Finset (Fin 21)) (h6:I₀.card=6)
    (hI₀:∀i∈I₀,wRow T r i=0):
    Module.finrank K (exteriorRelations T (Finset.univ\I₀))=6:=by
  classical
  let J:=Finset.univ\I₀
  have hz:∀i∉J,wRow T r i=0:=by
    intro i hi;apply hI₀
    by_contra hn;exact hi (by simp [J,hn])
  have he:=exteriorRelations_finrank h r hr J hz
  have hJc:J.card=15:=by simp [J,Finset.card_sdiff,h6]
  change Module.finrank K (exteriorRelations T J)+3*3=J.card at he
  rw [hJc] at he
  change Module.finrank K (exteriorRelations T J)=6
  omega

#print axioms plane_six_projected_rank730
#print axioms plane_six_relations_rank730
end M3Low223
