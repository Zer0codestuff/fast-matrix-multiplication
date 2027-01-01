import PermSound
namespace M3Graph

private theorem fold_mask_bit (L : List α) (f : α→Bool) (idx : α→Nat) (z k : Nat) :
    (L.foldl (fun m x => if f x then m ||| (1 <<< idx x) else m) z).testBit k =
      (z.testBit k || L.any fun x => f x && idx x == k) := by
  induction L generalizing z with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : f x = true
    · simp [h,Nat.shiftLeft_eq,Nat.testBit_two_pow, Bool.or_assoc]
      by_cases he : idx x=k
      · have hb : (idx x==k)=true := by simpa using he
        simp [he,hb]
      · have hb : (idx x==k)=false := beq_eq_false_iff_ne.mpr he
        simp [he,hb]
    · have h' : f x=false := by simpa using h
      simp [h']

private theorem pairIndex_inj (m i j u v : Nat) (hj:j<m) (hv:v<m)
    (he : i*m+j=u*m+v) : i=u ∧ j=v := by
  have hm : 0<m := by omega
  have hmod := congrArg (·%m) he
  have hjv : j=v := by
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hv] using hmod
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he),rfl⟩

def relationMask (s : Counts) (a b : Nat) (f : Nat→Nat→Bool) : Nat :=
  (pairs (vertices s a) (vertices s b)).foldl
    (fun m ij => if f ij.1 ij.2 then m ||| (1 <<< (ij.1*s.size b+ij.2)) else m) 0

theorem relationMask_bit (s : Counts) (a b i j : Nat) (f : Nat→Nat→Bool)
    (hi:i<s.size a) (hj:j<s.size b) :
    (relationMask s a b f).testBit (i*s.size b+j)=f i j := by
  unfold relationMask
  rw [fold_mask_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hf : f i j=true
  · rw [hf]
    apply List.any_eq_true.mpr
    refine ⟨(i,j),?_,by simp [hf]⟩
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  · have hf' : f i j=false := by simpa using hf
    rw [hf']
    apply List.any_eq_false.mpr
    intro x hx htrue
    simp only [Bool.and_eq_true] at htrue
    have h := htrue
    obtain ⟨u,v⟩ := x
    have hx' : (u,v)∈pairs (vertices s a) (vertices s b) := hx
    unfold pairs at hx'
    rcases List.mem_flatMap.mp hx' with ⟨u',hu,hx''⟩
    rcases List.mem_map.mp hx'' with ⟨v',hv,he⟩
    have hpair : (u',v')=(u,v) := he
    cases hpair
    have hv' : v<s.size b := List.mem_range.mp hv
    have heq : u*s.size b+v=i*s.size b+j := by simpa using h.2
    obtain ⟨hU,hV⟩ := pairIndex_inj _ _ _ _ _ hv' hj heq
    subst u
    subst v
    simp [hf'] at h

theorem Graph.edge_symm (s : Counts) (g : Graph) (a i b j : Nat) :
    g.edge s a i b j = g.edge s b j a i := by
  by_cases h0:a=0 <;> by_cases h1:a=1 <;> by_cases h2:a=2 <;>
  by_cases k0:b=0 <;> by_cases k1:b=1 <;> by_cases k2:b=2 <;>
  simp_all [Graph.edge]

theorem Graph.edge_self (s : Counts) (g : Graph) (a i j : Nat) :
    g.edge s a i a j = false := by
  by_cases h0:a=0 <;> by_cases h1:a=1 <;> by_cases h2:a=2 <;> simp_all [Graph.edge]

def relabeledMask (s : Counts) (g : Graph) (ax : List Nat)
    (ps : List Nat × List Nat × List Nat) (a b : Nat) : Nat :=
  relationMask s a b (fun i j =>
    g.edge s (permAxis ax a) (permAt ps a i) (permAxis ax b) (permAt ps b j))

theorem Graph.relabel_edge (s : Counts) (g : Graph) (ax : List Nat)
    (ps : List Nat × List Nat × List Nat) (a i b j : Nat)
    (ha : a<3) (hb : b<3) (hi : i<s.size a) (hj : j<s.size b) :
    (g.relabel s ax ps).edge s a i b j =
      g.edge s (permAxis ax a) (permAt ps a i) (permAxis ax b) (permAt ps b j) := by
  have hA : a=0∨a=1∨a=2 := by omega
  have hB : b=0∨b=1∨b=2 := by omega
  rcases hA with h0|h1|h2 <;> rcases hB with k0|k1|k2 <;> subst a <;> subst b
  · simp [Graph.edge_self]
  · change (relabeledMask s g ax ps 0 1).testBit (i*s.b+j)=_
    exact relationMask_bit s 0 1 i j _ hi hj
  · change (relabeledMask s g ax ps 2 0).testBit (j*s.a+i)=_
    exact (relationMask_bit s 2 0 j i _ hj hi).trans (Graph.edge_symm s g _ _ _ _)
  · change (relabeledMask s g ax ps 0 1).testBit (j*s.b+i)=_
    exact (relationMask_bit s 0 1 j i _ hj hi).trans (Graph.edge_symm s g _ _ _ _)
  · simp [Graph.edge_self]
  · change (relabeledMask s g ax ps 1 2).testBit (i*s.c+j)=_
    exact relationMask_bit s 1 2 i j _ hi hj
  · change (relabeledMask s g ax ps 2 0).testBit (i*s.a+j)=_
    exact relationMask_bit s 2 0 i j _ hi hj
  · change (relabeledMask s g ax ps 1 2).testBit (j*s.c+i)=_
    exact (relationMask_bit s 1 2 j i _ hj hi).trans (Graph.edge_symm s g _ _ _ _)
  · simp [Graph.edge_self]

end M3Graph
