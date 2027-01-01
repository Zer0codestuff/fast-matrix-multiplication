import SevenCoveredRow627
import RankFiveSliceObstruction
/-! Mixed covered selector support-five: row proportionality is excluded
directly by the already verified common-row two-test bound. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem covered_W_span (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (r:Vec3 K) (hr:r∉K∙Q.p)
    (hW:S.W Q.M.l=Matrix.vecMulVec P.t r):
    activeV S.rotate Q.G=rowOnlyBank (K∙Q.p)⊔K∙S.W Q.M.l:=by
  classical
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  have hG5:Q.G.card=5:=(Q.covered_support h hcov).2
  have hrow:rowOnlyBank (K∙Q.p)≤activeV S.rotate Q.G:=native_rowbank_le_activeV730 h.rotate D.q Q.p hq
  have hcol:pointBank D.q≤activeU S.rotate Q.G:=pointBank_le_activeU h.rotate D.q Q.p Q.hp
  have hV:S.V Q.M.l∉pointBank D.q:=by
    intro hm;exact Q.hl ((projectedWord730_zero_iff S D.q Q.p D.j0 D.hq Q.M.l).mpr (Or.inr hm))
  have hVl:pointBank D.q⊔K∙S.V Q.M.l≤activeU S.rotate Q.G:=
    sup_le hcol ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem S.rotate _ _ Q.hlG))
  have hVdim:=Submodule.finrank_mono hVl
  rw [Submodule.finrank_sup_span_singleton hV,pointBank_finrank D.q hq,Fintype.card_fin] at hVdim
  have hSmith:=native_slice_sylvester h.rotate Q.test
  change Module.finrank K (activeU S.rotate Q.G)+Module.finrank K (activeV S.rotate Q.G)≤
    (Q.G.card+Fintype.card (Fin 3)*Module.finrank K Q.test.mulVecLin.range) at hSmith
  rw [hG5,show Q.test=Matrix.vecMulVec D.q Q.p from rfl,outer_range_eq_point D.q Q.p Q.hp,
    finrank_span_singleton hq,Fintype.card_fin] at hSmith
  have hWnot:S.W Q.M.l∉rowOnlyBank (K∙Q.p):=by
    intro hm
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord P.ht
    apply hr
    apply (Submodule.smul_mem_iff _ hj).mp
    have he:S.W Q.M.l j∈K∙Q.p:=hm j
    rw [hW] at he
    convert he using 1
    funext k;rfl
  have hs:rowOnlyBank (K∙Q.p)⊔K∙S.W Q.M.l≤activeV S.rotate Q.G:=
    sup_le hrow ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨Q.M.l,Q.hlG⟩,rfl⟩))
  apply (Submodule.eq_of_le_of_finrank_le hs ?_).symm
  rw [Submodule.finrank_sup_span_singleton hWnot,rowOnlyBank_finrank,finrank_span_singleton Q.hp,Fintype.card_fin]
  omega


end SevenBase627
#print axioms SevenBase627.covered_W_span
end M3Low627
