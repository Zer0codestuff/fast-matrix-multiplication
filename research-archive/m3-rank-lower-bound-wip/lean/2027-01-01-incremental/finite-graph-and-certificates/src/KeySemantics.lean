import NormalizeConstruction
namespace M3Graph

private theorem gridIndex_lt (m n i j:Nat) (hi:i<m) (hj:j<n):i*n+j<m*n := by
  have hh:=Nat.mul_le_mul_right n (show i+1≤m by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

private theorem suffix_bound (s:Counts) (g:Graph) (hb:g.bounded s=true):
    g.bc*2^(s.c*s.a)+g.ca < 2^(s.b*s.c+s.c*s.a) := by
  have h:g.ab<2^(s.a*s.b) ∧ g.bc<2^(s.b*s.c) ∧ g.ca<2^(s.c*s.a):=of_decide_eq_true hb
  rw [Nat.pow_add]
  have hh:=Nat.mul_le_mul_right (2^(s.c*s.a))
    (show g.bc+1≤2^(s.b*s.c) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

private theorem key_ab_bit (s:Counts) (g:Graph) (hb:g.bounded s=true) (k:Nat):
    (g.key s).testBit (s.b*s.c+s.c*s.a+k)=g.ab.testBit k := by
  have h:=Nat.testBit_two_pow_mul_add g.ab (suffix_bound s g hb) (s.b*s.c+s.c*s.a+k)
  have he:g.key s=2^(s.b*s.c+s.c*s.a)*g.ab+(g.bc*2^(s.c*s.a)+g.ca):=by
    simp [Graph.key,Nat.mul_comm (2^(s.b*s.c+s.c*s.a)) g.ab,Nat.add_assoc]
  rw [he,h]
  simp

private theorem key_bc_bit (s:Counts) (g:Graph) (hb:g.bounded s=true) (k:Nat) (hk:k<s.b*s.c):
    (g.key s).testBit (s.c*s.a+k)=g.bc.testBit k := by
  have h0:g.ab<2^(s.a*s.b) ∧ g.bc<2^(s.b*s.c) ∧ g.ca<2^(s.c*s.a):=of_decide_eq_true hb
  have h:=Nat.testBit_two_pow_mul_add g.ab (suffix_bound s g hb) (s.c*s.a+k)
  have he:g.key s=2^(s.b*s.c+s.c*s.a)*g.ab+(g.bc*2^(s.c*s.a)+g.ca):=by
    simp [Graph.key,Nat.mul_comm (2^(s.b*s.c+s.c*s.a)) g.ab,Nat.add_assoc]
  rw [he,h,if_pos (by omega)]
  rw [Nat.mul_comm g.bc (2^(s.c*s.a)),Nat.testBit_two_pow_mul_add g.bc h0.2.2]
  simp

private theorem key_ca_bit (s:Counts) (g:Graph) (hb:g.bounded s=true) (k:Nat) (hk:k<s.c*s.a):
    (g.key s).testBit k=g.ca.testBit k := by
  have h0:g.ab<2^(s.a*s.b) ∧ g.bc<2^(s.b*s.c) ∧ g.ca<2^(s.c*s.a):=of_decide_eq_true hb
  have h:=Nat.testBit_two_pow_mul_add g.ab (suffix_bound s g hb) k
  have he:g.key s=2^(s.b*s.c+s.c*s.a)*g.ab+(g.bc*2^(s.c*s.a)+g.ca):=by
    simp [Graph.key,Nat.mul_comm (2^(s.b*s.c+s.c*s.a)) g.ab,Nat.add_assoc]
  rw [he,h,if_pos (by omega)]
  rw [Nat.mul_comm g.bc (2^(s.c*s.a)),Nat.testBit_two_pow_mul_add g.bc h0.2.2,if_pos hk]

/-- Every in-range literal incidence edge agrees with the bit-encoded
edge evaluator used by all kernel checker atoms. -/
theorem keyEdge_eq (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (a i b j:Nat) (ha:a<3) (hb':b<3) (hi:i<s.size a) (hj:j<s.size b):
    edgeVal Ops.bool s (g.key s).testBit a i b j=g.edge s a i b j := by
  have ha':a=0∨a=1∨a=2:=by omega
  have hb'':b=0∨b=1∨b=2:=by omega
  rcases ha' with rfl|rfl|rfl <;> rcases hb'' with rfl|rfl|rfl
  · simp [edgeVal,edgeIndex,Graph.edge,Ops.bool]
  · change (g.key s).testBit (s.b*s.c+s.c*s.a+i*s.b+j)=g.ab.testBit (i*s.b+j)
    simpa [Nat.add_assoc] using key_ab_bit s g hb (i*s.b+j)
  · change (g.key s).testBit (j*s.a+i)=g.ca.testBit (j*s.a+i)
    exact key_ca_bit s g hb _ (gridIndex_lt _ _ _ _ hj hi)
  · change (g.key s).testBit (s.b*s.c+s.c*s.a+j*s.b+i)=g.ab.testBit (j*s.b+i)
    simpa [Nat.add_assoc] using key_ab_bit s g hb (j*s.b+i)
  · simp [edgeVal,edgeIndex,Graph.edge,Ops.bool]
  · change (g.key s).testBit (s.c*s.a+i*s.c+j)=g.bc.testBit (i*s.c+j)
    simpa [Nat.add_assoc] using key_bc_bit s g hb (i*s.c+j) (gridIndex_lt _ _ _ _ hi hj)
  · change (g.key s).testBit (i*s.a+j)=g.ca.testBit (i*s.a+j)
    exact key_ca_bit s g hb _ (gridIndex_lt _ _ _ _ hi hj)
  · change (g.key s).testBit (s.c*s.a+j*s.c+i)=g.bc.testBit (j*s.c+i)
    simpa [Nat.add_assoc] using key_bc_bit s g hb (j*s.c+i) (gridIndex_lt _ _ _ _ hj hi)
  · simp [edgeVal,edgeIndex,Graph.edge,Ops.bool]

#print axioms keyEdge_eq
end M3Graph
