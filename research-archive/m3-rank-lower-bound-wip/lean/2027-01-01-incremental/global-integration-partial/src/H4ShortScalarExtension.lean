import H4PureShortKernel
import ScalarExtensionSpanRank

/-! Lift the pure short kernel to an algebraically closed scalar
extension, then descend the image-plane inequality. The actual
length-two chain lives over the rational source field. -/
noncomputable section
namespace M3Integration
open Classical Module M3Atoms
open scoped Matrix BigOperators
variable {F L:Type*} [Field F] [Field L]

abbrev ShortKernel (r:Fin 7→Fin 3→F):= (movingHankel6 r).mulVecLin.ker

def shortMap (e:F→+*L) (x:Fin 2×Fin 3→F):Fin 2×Fin 3→L:=fun j=>e (x j)

def mapHankelRows (e:F→+*L) (r:Fin 7→Fin 3→F):Fin 7→Fin 3→L:=fun j q=>e (r j q)

theorem mapped_short_kernel_mem (e:F→+*L) (r:Fin 7→Fin 3→F) (x:ShortKernel r):
    shortMap e x.val∈ShortKernel (mapHankelRows e r) := by
  apply LinearMap.mem_ker.mpr
  funext j
  change (∑k:Fin 2×Fin 3,e (movingHankel6 r j k)*e (x.val k))=0
  simp only [←map_mul,←map_sum]
  change e ((movingHankel6 r).mulVec x.val j)=0
  rw [show (movingHankel6 r).mulVec x.val=0 from LinearMap.mem_ker.mp x.property]
  exact map_zero e

theorem mapped_short_kernel_rank (e:F→+*L) (r:Fin 7→Fin 3→F):
    Module.finrank F (ShortKernel r)=Module.finrank L (ShortKernel (mapHankelRows e r)) := by
  have hr:(movingHankel6 (mapHankelRows e r)).rank=(movingHankel6 r).rank:=by
    rw [←Matrix.finrank_span_range_col,←Matrix.finrank_span_range_col]
    exact scalar_extension_span_finrank e (movingHankel6 r).col
  have h1:=(movingHankel6 r).mulVecLin.finrank_range_add_finrank_ker
  have h2:=(movingHankel6 (mapHankelRows e r)).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h1 h2
  rw [hr] at h2
  change _=Module.finrank L ((movingHankel6 (mapHankelRows e r)).mulVecLin.ker)
  change Module.finrank F ((movingHankel6 r).mulVecLin.ker)=_
  omega

theorem mapped_short_pure_descends (e:F→+*L) (r:Fin 7→Fin 3→F)
    (hNo:∀a:Fin 2→L,∀v:Fin 3→L,a≠0→v≠0→shortRuling a v∉ShortKernel (mapHankelRows e r)):
    ∀a:Fin 2→F,∀v:Fin 3→F,a≠0→v≠0→shortRuling a v∉ShortKernel r := by
  intro a v ha hv hmem
  let a':Fin 2→L:=fun j=>e (a j)
  let v':Fin 3→L:=fun j=>e (v j)
  have ha':a'≠0:=by intro hz;apply ha;funext j;exact e.injective (by simpa [a'] using congrFun hz j)
  have hv':v'≠0:=by intro hz;apply hv;funext j;exact e.injective (by simpa [v'] using congrFun hz j)
  apply hNo a' v' ha' hv'
  have h:=mapped_short_kernel_mem e r ⟨shortRuling a v,hmem⟩
  convert h using 1
  funext j
  exact (map_mul e _ _).symm

theorem mapped_short_basis_span (e:F→+*L) (r:Fin 7→Fin 3→F) (n:Nat)
    (b:Basis (Fin n) F (ShortKernel r)):
    Submodule.span L (Set.range fun j=>shortMap e (b j).val)=ShortKernel (mapHankelRows e r) := by
  let J:=ShortKernel r
  let J':=ShortKernel (mapHankelRows e r)
  have hLI:LinearIndependent F (fun j=>(b j).val):=b.linearIndependent.map' J.subtype (LinearMap.ker_eq_bot.mpr J.subtype_injective)
  have hLI':LinearIndependent L (fun j=>shortMap e (b j).val):=vector_family_scalar_independent e _ hLI
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact mapped_short_kernel_mem e r (b j)
  · rw [finrank_span_eq_card hLI',Fintype.card_fin,←mapped_short_kernel_rank e r]
    exact le_of_eq (by rw [Module.finrank_eq_card_basis b,Fintype.card_fin])

def ambientShortRow (F:Type*) [Field F] (k:Fin 2):(Fin 2×Fin 3→F)→ₗ[F](Fin 3→F) where
  toFun x:=fun j=>x (k,j)
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem shortRow_range_eq_map (r:Fin 7→Fin 3→F) (k:Fin 2):
    (shortRow r k).range=(ShortKernel r).map (ambientShortRow F k) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem original_short_basis_range (r:Fin 7→Fin 3→F) (n:Nat)
    (b:Basis (Fin n) F (ShortKernel r)) (k:Fin 2):
    (shortRow r k).range=Submodule.span F (Set.range fun j=>shortRow r k (b j)) := by
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    rw [←b.sum_repr z,map_sum]
    exact Submodule.sum_mem _ (fun j _=>by rw [map_smul];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact ⟨b j,rfl⟩

theorem extended_short_basis_range (e:F→+*L) (r:Fin 7→Fin 3→F) (n:Nat)
    (b:Basis (Fin n) F (ShortKernel r)) (k:Fin 2):
    (shortRow (mapHankelRows e r) k).range=Submodule.span L (Set.range fun j q=>e (shortRow r k (b j) q)) := by
  rw [shortRow_range_eq_map,←mapped_short_basis_span e r n b,Submodule.map_span]
  congr 1
  rw [←Set.range_comp]
  rfl

theorem short_range_distinct_descends (e:F→+*L) (r:Fin 7→Fin 3→F)
    (hNe:(shortRow (mapHankelRows e r) 0).range≠(shortRow (mapHankelRows e r) 1).range):
    (shortRow r 0).range≠(shortRow r 1).range := by
  intro he
  apply hNe
  let n:=Module.finrank F (ShortKernel r)
  let b:=Module.finBasisOfFinrankEq F (ShortKernel r) (rfl:Module.finrank F (ShortKernel r)=n)
  rw [extended_short_basis_range e r n b,extended_short_basis_range e r n b]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    apply scalar_extension_span_mem e (fun j=>shortRow r 1 (b j))
    rw [←original_short_basis_range r n b,←he]
    exact ⟨b j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    apply scalar_extension_span_mem e (fun j=>shortRow r 0 (b j))
    rw [←original_short_basis_range r n b,he]
    exact ⟨b j,rfl⟩

set_option pp.fullNames true
#print axioms mapped_short_kernel_mem
#print axioms mapped_short_kernel_rank
#print axioms mapped_short_pure_descends
#print axioms mapped_short_basis_span
#print axioms shortRow_range_eq_map
#print axioms original_short_basis_range
#print axioms extended_short_basis_range
#print axioms short_range_distinct_descends
end M3Integration
