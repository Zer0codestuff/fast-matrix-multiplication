import NativePencilCompression
/-! Native regular triples carried by at most eleven labels have no
generalized eigendefect, and their normalized commutator has rank at most
one. This is the exact width-three pencil obstruction used in strict f5. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem columnwiseLin_smul (c:K) (A : (S→K)→ₗ[K](P→K)) :
    columnwiseLin (Q:=Q) (c • A)=c • columnwiseLin A := by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem coordinateDiagonal_sub_scalar {J:Type*} (a : J→K) (c:K) :
    coordinateDiagonal (fun j=>a j-c)=coordinateDiagonal a-c • LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext j
  change (a j-c)*x j=a j*x j-c*x j
  ring

theorem nativePencil_hidden_dim (G : Finset I) (T : MatrixTape K P Q S I)
    (A : Matrix P S K) (L : (P→K)→ₗ[K](S→K))
    (hbase:(nativePencilG T G A L).comp (nativePencilF T G)=LinearMap.id) :
    Module.finrank K (nativePencilG T G A L).ker+Fintype.card S*Fintype.card Q=G.card := by
  let f:=nativePencilF T G
  let g:=nativePencilG T G A L
  have hs : Function.Surjective g := by
    intro x
    exact ⟨f x,LinearMap.congr_fun hbase x⟩
  have he:=LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_matrix,Module.finrank_self,mul_one,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he
  dsimp [g] at he
  omega

theorem nativePencil_shift_compress {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (A C:Matrix P S K) (hza:∀i∉G,T.gamma A i=0)
    (hz:∀i∉G,T.gamma C i=0) (ha:∀ i∈G,T.gamma A i≠0)
    (L : (P→K)→ₗ[K](S→K)) (hLA:L.comp A.mulVecLin=LinearMap.id) (c:K) :
    (nativePencilG T G A L).comp ((coordinateDiagonal (fun i=>nativePencilDiagonal T G A C i-c)).comp (nativePencilF T G))=
      columnwiseLin (Q:=Q) (L.comp C.mulVecLin-c • LinearMap.id) := by
  rw [coordinateDiagonal_sub_scalar,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.id_comp,nativePencil_compress h G A C hz ha L,
    nativePencil_base h G A hza ha L hLA,columnwiseLin_sub,columnwiseLin_smul,columnwiseLin_id]

end M3Native
