import CommonRowEightPhysical

/-! x5=0 exceptional annihilator branch. The kernel of the three
free first-column coordinates has dimension at least two; all its
members have only column2 possibly nonzero. Its physical column
image therefore contains a genuine two-dimensional row-point
pencil, supported by the four residual zero-mask labels and the
four old labels7–10. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def starThreeCoord:Mat3 K→ₗ[K](Fin 3→K) where
  toFun B:=![B 0 0,B 1 1,B 2 0]
  map_add' x y:=by funext j;fin_cases j <;>rfl
  map_smul' c x:=by funext j;fin_cases j <;>rfl

noncomputable def starPencilKernel:Submodule K D.StarAnn:=(starThreeCoord.comp D.StarAnn.subtype).ker

def colTwo:Mat3 K→ₗ[K]Vec3 K where
  toFun M:=M.col 2
  map_add' x y:=rfl
  map_smul' t x:=rfl

noncomputable def pencilColMap:D.starPencilKernel→ₗ[K]Vec3 K:=colTwo.comp (D.StarAnn.subtype.comp D.starPencilKernel.subtype)

theorem starPencilKernel_dim_ge_two (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4):
    2≤Module.finrank K D.starPencilKernel:=by
  classical
  have hmin:=D.starAnn_dim_ge5 h2 hz
  have hr:=LinearMap.finrank_range_add_finrank_ker (starThreeCoord.comp D.StarAnn.subtype)
  have hmax:=Submodule.finrank_le (starThreeCoord.comp D.StarAnn.subtype).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
  change _+Module.finrank K D.starPencilKernel=_ at hr
  omega

theorem starPencilKernel_is_row (hf:D.gFive=0) (hg:D.gSix≠0) (hx:D.C.x 5=0) (x:D.starPencilKernel):
    x.val.val=dyad (D.pencilColMap x) (![0,0,1]:Vec3 K):=by
  classical
  let B:Mat3 K:=x.val.val
  have h0:starThreeCoord B=0:=LinearMap.mem_ker.mp x.property
  have h00:B 0 0=0:=congrFun h0 (0:Fin 3)
  have h11:B 1 1=0:=congrFun h0 (1:Fin 3)
  have h20:B 2 0=0:=congrFun h0 (2:Fin 3)
  have hh:=D.star_ann_constraints B x.val.property hf
  have h21:B 2 1=0:=(mul_eq_zero.mp (hh.2.1.trans h20)).resolve_left hg
  have h01:B 0 1=0:=by simpa [hx,h00] using hh.2.2.2.1
  change B=dyad (B.col 2) (![0,0,1]:Vec3 K)
  ext i j;fin_cases i <;>fin_cases j <;>simp [dyad,Matrix.vecMulVec_apply,Matrix.col,h00,h11,h20,h21,h01,hh.1]

theorem pencilColMap_inj (hf:D.gFive=0) (hg:D.gSix≠0) (hx:D.C.x 5=0):Function.Injective D.pencilColMap:=by
  classical
  intro x y he
  apply Subtype.ext;apply Subtype.ext
  change x.val.val=y.val.val
  rw [D.starPencilKernel_is_row hf hg hx x,D.starPencilKernel_is_row hf hg hx y,he]

theorem starPencil_two_plane (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4) (hx:D.C.x 5=0):
    ∃H:Submodule K (Vec3 K),Module.finrank K H=2∧∀a∈H,dyad a (![0,0,1]:Vec3 K)∈D.StarAnn:=by
  classical
  obtain ⟨hf,hg⟩:=D.star_gFive_zero_gSix_nonzero h2 hz
  have hd:=D.starPencilKernel_dim_ge_two h2 hz
  have he:2≤Module.finrank K D.pencilColMap.range:=by rwa [LinearMap.finrank_range_of_inj (D.pencilColMap_inj hf hg hx)]
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=D.pencilColMap.range) (n:=2) he
  let H:Submodule K (Vec3 K):=(Submodule.span K (Set.range v)).map D.pencilColMap.range.subtype
  have hH:Module.finrank K H=2:=by
    rw [←(Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  refine ⟨H,hH,?_⟩
  intro a ha
  obtain ⟨w,hw,rfl⟩:=ha
  obtain ⟨x,hxw⟩:=w.property
  change D.pencilColMap x=w.val at hxw
  change dyad w.val (![0,0,1]:Vec3 K)∈D.StarAnn
  rw [←hxw,←D.starPencilKernel_is_row hf hg hx x]
  exact x.val.property

end ExactTriangleChart
#print axioms ExactTriangleChart.starPencilKernel_dim_ge_two
#print axioms ExactTriangleChart.starPencilKernel_is_row
#print axioms ExactTriangleChart.starPencil_two_plane
end M3TwoTriangle
