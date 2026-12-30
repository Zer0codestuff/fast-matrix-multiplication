import NativePencilRegularHelpers
/-! Native regular triples carried by at most eleven labels have no
generalized eigendefect, and their normalized commutator has rank at most
one. This is the exact width-three pencil obstruction used in strict f5. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem native_regular_pencil_defect_zero {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (G : Finset I) (hG:G.card≤11)
    (A C:Matrix P S K) (hza:∀i∉G,T.gamma A i=0) (hz:∀i∉G,T.gamma C i=0)
    (ha:∀ i∈G,T.gamma A i≠0) (L:(P→K)→ₗ[K](S→K))
    (hLA:L.comp A.mulVecLin=LinearMap.id) (c:K) :
    let M:=L.comp C.mulVecLin-c • LinearMap.id
    M.ker⊓M.range=(⊥ : Submodule K (S→K)) := by
  let f:=nativePencilF T G
  let g:=nativePencilG T G A L
  let a:=fun i=>nativePencilDiagonal T G A C i-c
  have hbase:=nativePencil_base h G A hza ha L hLA
  have hhidden:=nativePencil_hidden_dim G T A L hbase
  rw [hs,hq] at hhidden
  change Module.finrank K g.ker+3*3=G.card at hhidden
  have hdef:=compressed_defect_rank_bound f g hbase (coordinateDiagonal a) (coordinateZeroProjection a)
    (coordinateZeroProjection_PD a) (coordinateZeroProjection_fix a) (coordinateZeroProjection_ker a)
  dsimp only at hdef
  rw [show g.comp ((coordinateDiagonal a).comp f)=columnwiseLin (Q:=Q) (L.comp C.mulVecLin-c • LinearMap.id) from
    nativePencil_shift_compress h G A C hza hz ha L hLA c,columnwiseLin_defect_dim,hq] at hdef
  apply Submodule.finrank_eq_zero.mp
  omega

end M3Native
