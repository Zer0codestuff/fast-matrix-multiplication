import BR09OldPivotRankPack


/- SOURCE SparseEchelonRank.lean -/
namespace M3Graph
open scoped Matrix
variable {K:Type*} [Field K]

/-- Rank contribution of a unit upper-triangular prefix of arbitrary
length. The lower-left block vanishes, upper-right block is arbitrary. -/
theorem echelon_prefix_rank_lower {k l:Nat}
    (A:Matrix (Fin (l+k)) (Fin (l+k)) K) (S:Matrix (Fin l) (Fin l) K)
    (hd:∀i:Fin (l+k),i.val < k → A i i=1)
    (hz:∀i j:Fin (l+k),j.val < k → j.val < i.val → A i j=0)
    (hS:∀i j:Fin l,A ⟨k+i.val,by omega⟩ ⟨k+j.val,by omega⟩=S i j):
    k+S.rank≤A.rank:=by
  let head:Fin k→Fin (l+k):=fun i=>⟨i.val,by omega⟩
  let tail:Fin l→Fin (l+k):=fun i=>⟨k+i.val,by omega⟩
  let H:=A.submatrix head head
  have ht:H.IsUpperTriangular:=by
    intro i j hj
    exact hz (head i) (head j) j.isLt (by exact hj)
  have hdiag:∀i:Fin k,H i i=1:=fun i=>hd (head i) i.isLt
  have hdet:H.det≠0:=by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hdiag]
  have hHrank:H.rank=k:=by
    rw [Matrix.rank_of_isUnit H ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet)),Fintype.card_fin]
  let P0:(Fin (l+k)→K)→ₗ[K](Fin l→K):={
    toFun:=fun x i=>x (tail i)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl}
  let Q0:(Fin (l+k)→K)→ₗ[K](Fin k→K):={
    toFun:=fun x i=>x (head i)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl}
  let P:=P0.domRestrict A.mulVecLin.range
  let Q: P.ker→ₗ[K](Fin k→K):=(Q0.domRestrict A.mulVecLin.range).domRestrict P.ker
  have hcol(j:Fin (l+k)):A.col j∈A.mulVecLin.range:=by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hr:S.mulVecLin.range≤P.range:=by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨⟨A.col (tail j),hcol (tail j)⟩,?_⟩
    funext i
    exact hS i j
  have hq:H.mulVecLin.range≤Q.range:=by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let v:A.mulVecLin.range:=⟨A.col (head j),hcol (head j)⟩
    have hv:v∈P.ker:=by
      apply LinearMap.mem_ker.mpr
      funext i
      change A (tail i) (head j)=0
      apply hz _ _ j.isLt
      change j.val<k+i.val
      omega
    exact ⟨⟨v,hv⟩,rfl⟩
  have hmr:=Submodule.finrank_mono hr
  have hmq:=Submodule.finrank_mono hq
  rw [Matrix.finrank_range_mulVecLin] at hmr hmq
  rw [hHrank] at hmq
  have hpdim:=LinearMap.finrank_range_add_finrank_ker P
  have hqdim:Module.finrank K Q.range ≤ Module.finrank K P.ker:=LinearMap.finrank_range_le Q
  rw [Matrix.finrank_range_mulVecLin] at hpdim
  omega

end M3Graph
#print axioms M3Graph.echelon_prefix_rank_lower
