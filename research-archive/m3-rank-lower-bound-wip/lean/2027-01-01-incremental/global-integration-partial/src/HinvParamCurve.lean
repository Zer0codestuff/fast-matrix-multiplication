import HinvHomVeronese

/-! Invertible short Hankel matrix gives exact projective parameter
fiber of the long normal bank along each quadratic Veronese direction. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def shortHankelEquiv (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) :
    (Fin 2×Fin 3→F)≃ₗ[F](Fin 6→F):=LinearEquiv.ofBijective _ h

def longNormalParam (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin) (s t:F):
    Fin 3×Fin 3→F :=
  homogeneousRootFactor s t ((shortHankelEquiv r h).symm (veroneseHom s t 5))

theorem longNormalParam_nonzero (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (s t:F) (hn:s≠0∨t≠0):longNormalParam r h s t≠0 := by
  intro hz
  have he:homogeneousRootFactor s t ((shortHankelEquiv r h).symm (veroneseHom s t 5))=
      homogeneousRootFactor s t 0:=hz.trans (map_zero _).symm
  have hh:=homogeneousRootFactor_injective s t hn he
  have hzero:veroneseHom s t 5=0:=(shortHankelEquiv r h).symm.injective (hh.trans (map_zero _).symm)
  exact veroneseHom_nonzero s t hn hzero

theorem longNormalParam_mem (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (s t:F) (hn:s≠0∨t≠0):
    longNormalParam r h s t∈(movingHankel5 r).mulVecLin.ker⊓(evalLongHom s t).ker := by
  constructor
  · apply LinearMap.mem_ker.mpr
    funext k
    unfold longNormalParam
    change (movingHankel5 r).mulVec (homogeneousRootFactor s t ((shortHankelEquiv r h).symm (veroneseHom s t 5))) k=0
    rw [homogeneousRootFactor_hankel]
    have he: (movingHankel6 r).mulVec ((shortHankelEquiv r h).symm (veroneseHom s t 5))=
      veroneseHom s t 5:=(shortHankelEquiv r h).apply_symm_apply _
    rw [he,veroneseHom_recurrence,sub_self]
  · rw [←homogeneousRootFactor_range_eq_ker s t hn]
    exact ⟨_,rfl⟩

theorem longNormalParam_unique (r:Fin 7→Fin 3→F) (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (s t:F) (hn:s≠0∨t≠0)
    (w:Fin 3×Fin 3→F)
    (hw:w∈(movingHankel5 r).mulVecLin.ker⊓(evalLongHom s t).ker):
    w∈F∙longNormalParam r h s t := by
  have hw':w∈(homogeneousRootFactor s t).range:=by
    rw [homogeneousRootFactor_range_eq_ker s t hn]
    exact hw.2
  obtain ⟨x,rfl⟩:=hw'
  have hrec(k:Fin 5):s*(movingHankel6 r).mulVec x ⟨k.val+1,by omega⟩=
      t*(movingHankel6 r).mulVec x (Fin.castLE (by decide:5≤6) k):=by
    have he:=congrFun (LinearMap.mem_ker.mp hw.1) k
    change (movingHankel5 r).mulVec (homogeneousRootFactor s t x) k=0 at he
    rw [homogeneousRootFactor_hankel] at he
    exact sub_eq_zero.mp he
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
    (homogeneous_geometric_line s t hn _ hrec)
  have he:x=c • (shortHankelEquiv r h).symm (veroneseHom s t 5):=by
    apply (shortHankelEquiv r h).injective
    rw [map_smul,(shortHankelEquiv r h).apply_symm_apply]
    exact hc.symm
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  rw [longNormalParam,←map_smul,←he]

set_option pp.fullNames true
#print axioms longNormalParam_nonzero
#print axioms longNormalParam_mem
#print axioms longNormalParam_unique
end M3Integration
