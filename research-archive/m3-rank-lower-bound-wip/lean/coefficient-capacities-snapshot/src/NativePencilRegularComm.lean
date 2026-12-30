import NativePencilRegularHelpers
/-! Native regular triples carried by at most eleven labels have no
generalized eigendefect, and their normalized commutator has rank at most
one. This is the exact width-three pencil obstruction used in strict f5. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem native_regular_pencil_comm_rank_le_one {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (G : Finset I) (hG:G.card≤11)
    (A C E:Matrix P S K) (hza:∀i∉G,T.gamma A i=0) (hz:∀i∉G,T.gamma C i=0)
    (he:∀i∉G,T.gamma E i=0) (ha:∀ i∈G,T.gamma A i≠0) (L:(P→K)→ₗ[K](S→K))
    (hLA:L.comp A.mulVecLin=LinearMap.id) :
    let M:=L.comp C.mulVecLin
    let N:=L.comp E.mulVecLin
    Module.finrank K (M.comp N-N.comp M).range≤1 := by
  let f:=nativePencilF T G
  let g:=nativePencilG T G A L
  let a:=nativePencilDiagonal T G A C
  let b:=nativePencilDiagonal T G A E
  have hbase:=nativePencil_base h G A hza ha L hLA
  have hhidden:=nativePencil_hidden_dim G T A L hbase
  rw [hs,hq] at hhidden
  change Module.finrank K g.ker+3*3=G.card at hhidden
  have hc:=compressed_commutator_rank_bound f g hbase (coordinateDiagonal a) (coordinateDiagonal b) (coordinateDiagonal_comm a b)
  dsimp only at hc
  rw [show g.comp ((coordinateDiagonal a).comp f)=columnwiseLin (Q:=Q) (L.comp C.mulVecLin) from nativePencil_compress h G A C hz ha L,
    show g.comp ((coordinateDiagonal b).comp f)=columnwiseLin (Q:=Q) (L.comp E.mulVecLin) from nativePencil_compress h G A E he ha L,
    columnwiseLin_comp,columnwiseLin_comp,← columnwiseLin_sub,columnwiseLin_range_dim,hq] at hc
  omega

end M3Native
