import NormalizeConstruction
namespace M3Graph

theorem sortIndices_map_realizes (L : List Nat) (f : Nat→Nat) :
    (sortIndices (L.map f)).map (fun i=>f (rowAt L i))=(L.map f).mergeSort (·≤·) := by
  rw [←sortIndices_realizes (L.map f)]
  apply List.map_congr_left
  intro i hi
  have hp:=sortIndices_perm (L.map f)
  have hil:i<L.length := by
    have hh:=List.mem_range.mp (hp.mem_iff.mp hi)
    simpa using hh
  have him:i<(L.map f).length := by simpa using hil
  simp [rowAt_eq_getElem L i hil,rowAt_eq_getElem (L.map f) i him]

theorem identity_axis_mem (s : Counts) : [0,1,2]∈axisPerms s := by
  apply List.mem_filter.mpr
  refine ⟨permsFuel_complete axes [0,1,2] 3 (by decide) (by exact .refl _),?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i=0∨i=1∨i=2 := by simpa [axes] using hi
  have h:i<3 := by omega
  simp [permAxis_identity i h]

/-- Any column permutation of the A--C incidence bank can be followed by
independent row sorting of A and B, with precisely a literal graph orbit
representative. No extra incidence conditions are needed for this lemma. -/
theorem relabel_sorted_rows (s : Counts) (g : Graph) (p : List Nat)
    (hp:p.Perm (List.range s.c)) :
    ∃ h∈g.orbit s,
      rowMasksFromGraph s h 0 2=permRows p (rowMasksFromGraph s g 0 2) ∧
      rowMasksFromGraph s h 1 2=permRows p (rowMasksFromGraph s g 1 2) := by
  let A:=rowMasksFromGraph s g 0 2
  let B:=rowMasksFromGraph s g 1 2
  let pa:=sortIndices (A.map fun m=>permMask m p)
  let pb:=sortIndices (B.map fun m=>permMask m p)
  let ps:List Nat×List Nat×List Nat:=(pa,pb,p)
  have hpa:pa∈perms s.a := by simpa [pa,A,rowMasks_length,Counts.size] using (sortIndices_valid (A.map fun m=>permMask m p))
  have hpb:pb∈perms s.b := by simpa [pb,B,rowMasks_length,Counts.size] using (sortIndices_valid (B.map fun m=>permMask m p))
  have hps:ps∈permutations s := by
    unfold permutations
    exact List.mem_flatMap.mpr ⟨pa,hpa,List.mem_flatMap.mpr ⟨pb,hpb,List.mem_map.mpr ⟨p,perms_complete s.c hp,rfl⟩⟩⟩
  let h:=g.relabel s [0,1,2] ps
  refine ⟨h,?_,?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨[0,1,2],identity_axis_mem s,List.mem_map.mpr ⟨ps,hps,rfl⟩⟩
  constructor
  · rw [rowMasks_relabel s g ps hps 0 2 (by decide) (by decide)]
    change pa.map (fun i=>permMask (rowAt A i) p)=permRows p A
    exact sortIndices_map_realizes A (fun m=>permMask m p)
  · rw [rowMasks_relabel s g ps hps 1 2 (by decide) (by decide)]
    change pb.map (fun i=>permMask (rowAt B i) p)=permRows p B
    exact sortIndices_map_realizes B (fun m=>permMask m p)

end M3Graph
