import DiagonalExtension
import NativeFourSupport
/-! Native regular-pencil normalization by exact diagonal compression.
The width amplification is columnwise linear algebra. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S R I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype R] [Fintype I]

def columnwiseLin (L : (S→K)→ₗ[K](P→K)) : Matrix S Q K→ₗ[K]Matrix P Q K where
  toFun B := Matrix.of (fun p q=>L (fun s=>B s q) p)
  map_add' B D := by
    ext p q
    change L ((fun s=>B s q)+(fun s=>D s q)) p=(L (fun s=>B s q)+L (fun s=>D s q)) p
    rw [map_add]
  map_smul' c B := by
    ext p q
    change L (c • (fun s=>B s q)) p=(c • L (fun s=>B s q)) p
    rw [map_smul]

theorem columnwiseLin_apply (L : (S→K)→ₗ[K](P→K)) (B : Matrix S Q K) (p:P) (q:Q) :
    columnwiseLin L B p q=L (fun s=>B s q) p := rfl

theorem columnwiseLin_mulVec (C : Matrix P S K) : columnwiseLin (Q:=Q) C.mulVecLin=mulLeftLin C := by
  apply LinearMap.ext
  intro B
  ext p q
  rfl

theorem columnwiseLin_comp (A : (S→K)→ₗ[K](P→K)) (B : (R→K)→ₗ[K](S→K)) :
    (columnwiseLin (Q:=Q) A).comp (columnwiseLin (Q:=Q) B)=columnwiseLin (A.comp B) := by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem columnwiseLin_sub (A B : (S→K)→ₗ[K](P→K)) :
    columnwiseLin (Q:=Q) (A-B)=columnwiseLin A-columnwiseLin B := by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem columnwiseLin_id : columnwiseLin (Q:=Q) (LinearMap.id : (P→K)→ₗ[K](P→K))=LinearMap.id := by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem columnwiseLin_range (A : (S→K)→ₗ[K](P→K)) :
    (columnwiseLin (Q:=Q) A).range=columnBank A.range := by
  classical
  ext M
  constructor
  · rintro ⟨B,rfl⟩ q
    exact ⟨fun s=>B s q,rfl⟩
  · intro hM
    choose v hv using hM
    refine ⟨Matrix.of (fun s q=>v q s),?_⟩
    ext p q
    exact congrFun (hv q) p

theorem columnwiseLin_ker (A : (S→K)→ₗ[K](P→K)) :
    (columnwiseLin (Q:=Q) A).ker=columnBank A.ker := by
  ext M
  constructor
  · intro h q
    apply LinearMap.mem_ker.mpr
    funext p
    have he : columnwiseLin (Q:=Q) A M=0 := LinearMap.mem_ker.mp h
    exact congrArg (fun N : Matrix P Q K=>N p q) he
  · intro h
    apply LinearMap.mem_ker.mpr
    ext p q
    exact congrFun (LinearMap.mem_ker.mp (h q)) p

theorem columnwiseLin_defect_dim (A : (P→K)→ₗ[K](P→K)) :
    Module.finrank K ((columnwiseLin (Q:=Q) A).ker⊓(columnwiseLin (Q:=Q) A).range : Submodule K (Matrix P Q K))=
      Fintype.card Q*Module.finrank K (A.ker⊓A.range : Submodule K (P→K)) := by
  rw [columnwiseLin_range,columnwiseLin_ker]
  have he : (columnBank (Q:=Q) A.ker)⊓columnBank A.range=columnBank (A.ker⊓A.range) := by
    ext M
    constructor
    · intro h q
      exact ⟨h.1 q,h.2 q⟩
    · intro h
      exact ⟨fun q=>(h q).1,fun q=>(h q).2⟩
  rw [he,columnBank_finrank]

theorem columnwiseLin_range_dim (A : (P→K)→ₗ[K](P→K)) :
    Module.finrank K (columnwiseLin (Q:=Q) A).range=Fintype.card Q*Module.finrank K A.range := by
  rw [columnwiseLin_range,columnBank_finrank]

/-- The diagonal coefficient ratios of an exact test relative to a fixed
nonzero-coefficient regular test. -/
def nativePencilDiagonal (T : MatrixTape K P Q S I) (G : Finset I) (A C:Matrix P S K) : ↥G→K :=
  fun i=>T.gamma C i/T.gamma A i

def nativePencilF (T : MatrixTape K P Q S I) (G : Finset I) := betaRestrict T G

def nativePencilG (T : MatrixTape K P Q S I) (G : Finset I) (A : Matrix P S K)
    (L : (P→K)→ₗ[K](S→K)) : (↥G→K)→ₗ[K]Matrix S Q K :=
  (columnwiseLin L).comp (bankMap (fun i : ↥G=>T.gamma A i • T.U i))

theorem nativePencil_compress {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (A C : Matrix P S K) (hz:∀ i∉G,T.gamma C i=0)
    (ha:∀ i∈G,T.gamma A i≠0) (L : (P→K)→ₗ[K](S→K)) :
    (nativePencilG T G A L).comp ((coordinateDiagonal (nativePencilDiagonal T G A C)).comp (nativePencilF T G))=
      columnwiseLin (Q:=Q) (L.comp C.mulVecLin) := by
  classical
  rw [← columnwiseLin_comp,columnwiseLin_mulVec]
  apply LinearMap.ext
  intro B
  change columnwiseLin L (∑ i : ↥G,(T.gamma C i/T.gamma A i*T.beta B i) • (T.gamma A i • T.U i))=
    columnwiseLin L (C*B)
  congr 1
  have he (i : ↥G) : T.gamma C i/T.gamma A i*T.beta B i*T.gamma A i=T.beta B i*T.gamma C i := by
    field_simp [ha i i.property] <;> ring
  simp_rw [smul_smul,he]
  rw [← h.mul_cycleCB C B]
  rw [← (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.beta B i*T.gamma C i) • T.U i))]
  apply Finset.sum_subset (Finset.subset_univ G)
  intro i hi hnot
  simp [hz i hnot]

theorem nativePencil_base {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (A : Matrix P S K) (hz:∀ i∉G,T.gamma A i=0)
    (ha:∀ i∈G,T.gamma A i≠0) (L : (P→K)→ₗ[K](S→K))
    (hLA:L.comp A.mulVecLin=LinearMap.id) :
    (nativePencilG T G A L).comp (nativePencilF T G)=LinearMap.id := by
  have he:=nativePencil_compress h G A A hz ha L
  have hD : coordinateDiagonal (nativePencilDiagonal T G A A)=LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    change T.gamma A i/T.gamma A i*x i=x i
    rw [div_self (ha i i.property),one_mul]
  rw [hD,LinearMap.id_comp,hLA,columnwiseLin_id] at he
  exact he

#print axioms columnwiseLin_defect_dim
#print axioms nativePencil_compress
#print axioms nativePencil_base
end M3Native
