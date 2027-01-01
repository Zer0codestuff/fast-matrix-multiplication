import RowsFromGraph
namespace M3Graph

private theorem natMask_eq_of_grid (m n x y : Nat)
    (hx:x<2^(m*n)) (hy:y<2^(m*n))
    (h : ∀ i<m, ∀ j<n, x.testBit (i*n+j)=y.testBit (i*n+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk:k<m*n
  · have hn:0<n := by
      by_contra hn
      have he:n=0 := by omega
      simp [he] at hk
    let i:=k/n
    let j:=k%n
    have hi:i<m := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk)
    have hj:j<n := Nat.mod_lt _ hn
    have he:i*n+j=k := by
      dsimp [i,j]
      rw [Nat.mul_comm (k/n) n]
      exact Nat.div_add_mod k n
    simpa [he] using h i hi j hj
  · have hpow:2^(m*n)≤2^k := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hpow),Nat.testBit_lt_two_pow (hy.trans_le hpow)]

theorem Graph.eq_of_edges (s : Counts) (g h : Graph)
    (hg:g.bounded s=true) (hh:h.bounded s=true)
    (hab:∀ i<s.a,∀ j<s.b,g.edge s 0 i 1 j=h.edge s 0 i 1 j)
    (hbc:∀ i<s.b,∀ j<s.c,g.edge s 1 i 2 j=h.edge s 1 i 2 j)
    (hca:∀ i<s.c,∀ j<s.a,g.edge s 2 i 0 j=h.edge s 2 i 0 j) : g=h := by
  have bg : g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a) := of_decide_eq_true hg
  have bh : h.ab < 2^(s.a*s.b) ∧ h.bc < 2^(s.b*s.c) ∧ h.ca < 2^(s.c*s.a) := of_decide_eq_true hh
  have h0:g.ab=h.ab := natMask_eq_of_grid _ _ _ _ bg.1 bh.1 (by simpa [Graph.edge] using hab)
  have h1:g.bc=h.bc := natMask_eq_of_grid _ _ _ _ bg.2.1 bh.2.1 (by simpa [Graph.edge] using hbc)
  have h2:g.ca=h.ca := natMask_eq_of_grid _ _ _ _ bg.2.2 bh.2.2 (by simpa [Graph.edge] using hca)
  cases g; cases h
  simp_all

theorem reconstruct_from_rowMasks (s:Counts) (g:Graph) (hb:g.bounded s=true) :
    highGraph (rowMasksFromGraph s g 0 2) (rowMasksFromGraph s g 1 2) s.c
      (rowEdgeMask (rowMasksFromGraph s g 0 1) s.b)=g := by
  let A:=rowMasksFromGraph s g 0 2
  let B:=rowMasksFromGraph s g 1 2
  let M:=rowMasksFromGraph s g 0 1
  have hA:A.length=s.a := by simp [A,rowMasks_length,Counts.size]
  have hB:B.length=s.b := by simp [B,rowMasks_length,Counts.size]
  have hM:M.length=s.a := by simp [M,rowMasks_length,Counts.size]
  let G:= highGraph A B s.c (rowEdgeMask M s.b)
  have hG:G.bounded s=true := by
    change (highGraph A B s.c (rowEdgeMask M s.b)).bounded s=true
    rw [←hB]
    exact highGraph_bounded s A B M hA hB hM
  change G=g
  apply Graph.eq_of_edges s G g hG hb
  · intro i hi j hj
    change (rowEdgeMask M s.b).testBit (i*s.b+j)=_
    rw [rowEdgeMask_bit M s.b i j (by omega) hj,←rowAt_eq_getElem M i (by omega)]
    exact rowMasks_bit s g 0 1 i j (by simpa [Counts.size] using hi) (by simpa [Counts.size] using hj)
  · intro i hi j hj
    change (rowEdgeMask B s.c).testBit (i*s.c+j)=_
    rw [rowEdgeMask_bit B s.c i j (by omega) hj,←rowAt_eq_getElem B i (by omega)]
    exact rowMasks_bit s g 1 2 i j (by simpa [Counts.size] using hi) (by simpa [Counts.size] using hj)
  · intro i hi j hj
    change (transposeRowMask A s.c).testBit (i*s.a+j)=_
    rw [←hA,transposeRowMask_bit A s.c i j hi (by omega),←rowAt_eq_getElem A j (by omega)]
    rw [Graph.edge_symm]
    exact rowMasks_bit s g 0 2 j i (by simpa [Counts.size,hA] using hj) (by simpa [Counts.size] using hi)

end M3Graph
