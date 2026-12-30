import RankTwoSingularChart
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
/-! A rank-two map between three-dimensional spaces has a literal
basis chart diag(1,1,0), by complements of kernel and range. -/
open scoped BigOperators Matrix
namespace M3Native
variable {K V W:Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

theorem rankTwo_linear_chart (A:V→ₗ[K] W)
    (hv:Module.finrank K V=3) (hw:Module.finrank K W=3)
    (hA:Module.finrank K A.range=2) :
    ∃ bV : Module.Basis (Fin 3) K V,∃ bW : Module.Basis (Fin 3) K W,
      LinearMap.toMatrix bV bW A=rankTwoDiag := by
  classical
  obtain ⟨H,hH⟩:=Submodule.exists_isCompl A.ker
  obtain ⟨R,hR⟩:=Submodule.exists_isCompl A.range
  have hk:=LinearMap.finrank_range_add_finrank_ker A
  have hk1:Module.finrank K A.ker=1:=by omega
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq A.range R
  rw [hR.sup_eq_top,hR.inf_eq_bot,finrank_top,finrank_bot,hw,hA] at hr
  have hr1:Module.finrank K R=1:=by omega
  let f: H→ₗ[K] A.range:=A.rangeRestrict.comp H.subtype
  have hf1:Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have he : A x.val=0:=congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hm : x.val∈A.ker⊓H:=⟨LinearMap.mem_ker.mpr he,x.property⟩
    rw [hH.inf_eq_bot,Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact Subtype.ext hm
  have hf2:Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩:=y.property
    have he : x∈A.ker⊔H := by rw [hH.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv',rfl⟩:=Submodule.mem_sup.mp he
    refine ⟨⟨v,hv'⟩,Subtype.ext ?_⟩
    have hz:=LinearMap.mem_ker.mp hu
    rw [map_add,hz,zero_add] at hx
    exact hx
  let L:=LinearEquiv.ofBijective f ⟨hf1,hf2⟩
  let b:=Module.finBasisOfFinrankEq K _ hA
  let bk:=Module.finBasisOfFinrankEq K _ hk1
  let br:=Module.finBasisOfFinrankEq K _ hr1
  let bh:=b.map L.symm
  let cV:Module.Basis (Fin 2⊕Fin 1) K V:=(bh.prod bk).map (H.prodEquivOfIsCompl A.ker hH.symm)
  let cW:Module.Basis (Fin 2⊕Fin 1) K W:=(b.prod br).map (A.range.prodEquivOfIsCompl R hR)
  have hl(i:Fin 2) : A (cV (Sum.inl i))=cW (Sum.inl i) := by
    simp only [cV,cW,Module.Basis.map_apply,Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero,bh]
    have he:=L.apply_symm_apply (b i)
    exact congrArg Subtype.val he
  have hz(i:Fin 1) : A (cV (Sum.inr i))=0 := by
    simp only [cV,Module.Basis.map_apply,Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,Submodule.coe_zero,zero_add]
    exact LinearMap.mem_ker.mp (bk i).property
  let e : Fin 2⊕Fin 1 ≃ Fin 3 := finSumFinEquiv
  let bV:=cV.reindex e
  let bW:=cW.reindex e
  refine ⟨bV,bW,?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  have he0 : e.symm 0=Sum.inl 0:=by decide
  have he1 : e.symm 1=Sum.inl 1:=by decide
  have he2 : e.symm 2=Sum.inr 0:=by decide
  have h0 : A (bV 0)=bW 0 := by simpa only [bV,bW,Module.Basis.reindex_apply,he0] using hl 0
  have h1 : A (bV 1)=bW 1 := by simpa only [bV,bW,Module.Basis.reindex_apply,he1] using hl 1
  have h2 : A (bV 2)=0 := by simpa only [bV,Module.Basis.reindex_apply,he2] using hz 0
  fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,Module.Basis.repr_self_apply,rankTwoDiag,Matrix.diagonal_apply]

#print axioms rankTwo_linear_chart
end M3Native
