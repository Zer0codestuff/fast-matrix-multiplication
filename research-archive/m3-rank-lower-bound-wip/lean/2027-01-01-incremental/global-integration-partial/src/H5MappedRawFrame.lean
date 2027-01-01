import H5LeftNullExtension
import H5NormalFrame
import ScalarExtensionSpanRank

/-! The exact four-vector raw H5 normal frame extends to any
larger field. In particular every finite root of a primitive
response denominator can be tested after algebraic closure. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F L:Type*} [Field F] [Field L]

def h5RawVectors {r:Fin 7→Fin 3→F} (D:H5RawFrame r):Fin 4→Fin 3×Fin 3→F:=
  ![shortToLong 0 D.x.val,shortToLong 1 D.x.val,D.Q 0,D.Q 1]

theorem h5_raw_range_span {r:Fin 7→Fin 3→F} (D:H5RawFrame r):
    Submodule.span F (Set.range (h5RawVectors D))=longNormalBank r := by
  rw [←D.hSpan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0,rfl⟩
      · exact Submodule.subset_span ⟨1,rfl⟩
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨2,rfl⟩
      · exact Submodule.subset_span ⟨3,rfl⟩

theorem h5_long_map_mem (e:F→+*L) (r:Fin 7→Fin 3→F) (x:Fin 3×Fin 3→F)
    (hx:x∈longNormalBank r): (fun j=>e (x j))∈longNormalBank (mapHankelRows e r) := by
  apply LinearMap.mem_ker.mpr
  funext j
  change (∑k:Fin 3×Fin 3,e (movingHankel5 r j k)*e (x k))=0
  simp only [←map_mul,←map_sum]
  change e ((movingHankel5 r).mulVec x j)=0
  rw [show (movingHankel5 r).mulVec x=0 from LinearMap.mem_ker.mp hx]
  exact map_zero _

theorem h5_long_rank_map (e:F→+*L) (r:Fin 7→Fin 3→F):
    Module.finrank L (longNormalBank (mapHankelRows e r))=Module.finrank F (longNormalBank r) := by
  have he:(movingHankel5 (mapHankelRows e r)).rank=(movingHankel5 r).rank:=by
    rw [←Matrix.finrank_span_range_col,←Matrix.finrank_span_range_col]
    exact scalar_extension_span_finrank e (movingHankel5 r).col
  have h1:=(movingHankel5 r).mulVecLin.finrank_range_add_finrank_ker
  have h2:=(movingHankel5 (mapHankelRows e r)).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h1 h2
  rw [he] at h2
  change Module.finrank L (movingHankel5 (mapHankelRows e r)).mulVecLin.ker=
    Module.finrank F (movingHankel5 r).mulVecLin.ker
  omega

theorem h5_mapped_raw_span (e:F→+*L) {r:Fin 7→Fin 3→F} (D:H5RawFrame r):
    Submodule.span L (Set.range fun j p=>e (h5RawVectors D j p))=longNormalBank (mapHankelRows e r) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    apply h5_long_map_mem e r
    rw [←h5_raw_range_span D]
    exact Submodule.subset_span ⟨j,rfl⟩
  · rw [scalar_extension_span_finrank e (h5RawVectors D),h5_raw_range_span D,h5_long_rank_map e r]

theorem short_shift_map (e:F→+*L) (x:Fin 2×Fin 3→F) (j:Fin 2):
    shortToLong j (shortMap e x)=fun p=>e (shortToLong j x p) := by
  funext p
  unfold shortToLong
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  by_cases h:j.val≤p.1.val∧p.1.val<j.val+2
  · simp [h,shortMap]
  · simp [h]

def h5MapRawFrame (e:F→+*L) {r:Fin 7→Fin 3→F} (D:H5RawFrame r):H5RawFrame (mapHankelRows e r) := by
  let x:ShortKernel (mapHankelRows e r):=⟨shortMap e D.x.val,mapped_short_kernel_mem e r D.x⟩
  have hx:x≠0:=by
    intro hz
    apply D.hx
    apply Subtype.ext
    funext p
    have hh:=congrArg (fun z:ShortKernel (mapHankelRows e r)=>z.val p) hz
    exact e.injective (by simpa [x,shortMap] using hh)
  let Q:Fin 2→Fin 3×Fin 3→L:=fun j p=>e (D.Q j p)
  have hQ(j:Fin 2):Q j∈longNormalBank (mapHankelRows e r):=h5_long_map_mem e r _ (D.hQ j)
  have hRows:LinearIndependent L (![shortRow (mapHankelRows e r) 0 x,
      shortRow (mapHankelRows e r) 1 x]:Fin 2→Fin 3→L):=by
    have hh:=vector_family_scalar_independent e _ D.hRows
    convert hh using 1
    funext j p
    fin_cases j <;> rfl
  refine ⟨x,hx,hRows,Q,hQ,?_⟩
  let v:Fin 4→Fin 3×Fin 3→L:=fun j p=>e (h5RawVectors D j p)
  have he:v=![shortToLong 0 x.val,shortToLong 1 x.val,Q 0,Q 1]:=by
    funext j
    fin_cases j
    · exact (short_shift_map e D.x.val 0).symm
    · exact (short_shift_map e D.x.val 1).symm
    · rfl
    · rfl
  have hv:=h5_mapped_raw_span e D
  change Submodule.span L (Set.range v)=_ at hv
  rw [←hv,he]
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0,rfl⟩
      · exact Submodule.subset_span ⟨1,rfl⟩
    · apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨2,rfl⟩
      · exact Submodule.subset_span ⟨3,rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1,rfl⟩)

set_option pp.fullNames true
#print axioms h5_raw_range_span
#print axioms h5_long_map_mem
#print axioms h5_long_rank_map
#print axioms h5_mapped_raw_span
#print axioms short_shift_map
#print axioms h5MapRawFrame
end M3Integration
