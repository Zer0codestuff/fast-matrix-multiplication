import OneMissKillExtra
import SelectorSupport730

/-! Complete selectable case from the old two A stations and one
missed B station. Uses the actual projected-all-zero connector. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem flip_pair_LI (x y:Fin 3→K)
    (h:LinearIndependent K (![x,y] : Fin 2→Fin 3→K)):
    LinearIndependent K (![y,x] : Fin 2→Fin 3→K) := by
  apply (linearIndependent_equiv' (Equiv.swap (0:Fin 2) 1) (f:=![x,y]) (g:=![y,x]) ?_).mpr h
  funext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

set_option maxHeartbeats 800000 in
theorem one_miss_selector_impossible
    {T:Tape} (h:T.BrentExact)
    (a r q p t b:Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hq:q≠0) (hp:p≠0) (ht:t≠0) (hb:b≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀ G:Finset (Fin 21)) (hI₀:∀i∈I₀,wRow T r i=0)
    (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=G) (hG3:G.card=3) (hGsub:G⊆I₀)
    (X:Fin 21) (hX:X∈activeSlice T (Matrix.vecMulVec a r))
    (hα:T.alpha (Matrix.vecMulVec q p) X=1)
    (hs:∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0)
    (q0 p0 q1 p1:Fin 3→K) (hq0:q0≠0) (hp0:p0≠0) (hq1:q1≠0) (hp1:p1≠0)
    (hA0:(activeSlice T.rotate (Matrix.vecMulVec q0 p0)).card=3)
    (hA1:(activeSlice T.rotate (Matrix.vecMulVec q1 p1)).card=3)
    (hRows:LinearIndependent K (![p0,p1]:Fin 2→Fin 3→K))
    (hX0:X∉activeSlice T.rotate (Matrix.vecMulVec q0 p0))
    (hX1:X∉activeSlice T.rotate (Matrix.vecMulVec q1 p1))
    (hOnly:∀H,CAtom T.rotate H→H=activeSlice T.rotate (Matrix.vecMulVec q0 p0)∨
      H=activeSlice T.rotate (Matrix.vecMulVec q1 p1))
    (hO:∀i∈I₀\G,i∈activeSlice T.rotate (Matrix.vecMulVec q0 p0)∨
      i∈activeSlice T.rotate (Matrix.vecMulVec q1 p1)):False := by
  classical
  let O:=I₀\G
  have hd:Disjoint G O:=Finset.disjoint_left.mpr (fun i hi ho=>(Finset.mem_sdiff.mp ho).2 hi)
  have hVX:=isolated_X_in_pointBank h a r q p ha hr hq hC3 I₀ hI₀ X hX hα hs
  have hsup:∀i∉insert X (G∪O),T.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    apply hs
    · intro hm
      by_cases hg:i∈G
      · exact hi (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
      · exact hi (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm,hg⟩)))
    · intro he
      exact hi (he.symm ▸ Finset.mem_insert_self _ _)
  have hpoint:∀i∈G,T.W i∈pointBank t:=by
    intro i hi
    rw [←rankOne_support3_bank h.rotate.rotate t b ht hb (by simp) (by rwa [hG])]
    exact activeU_mem T.rotate.rotate _ i (by rwa [hG])
  have hzero:∀i∈O,T.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    rcases hO i hi with h0|h1
    · exact kill_extra_in_A h (by simp) q p t hq ht G O hG3 hpoint hd X hVX hsup
        q0 p0 q1 p1 hq0 hp0 hq1 hp1 hA0 hA1 hRows hX0 hO i hi h0
    · exact kill_extra_in_A h (by simp) q p t hq ht G O hG3 hpoint hd X hVX hsup
        q1 p1 q0 p0 hq1 hp1 hq0 hp0 hA1 hA0 (flip_pair_LI _ _ hRows) hX1
        (fun i hi=>(hO i hi).symm) i hi h1
  obtain ⟨j0,hj0⟩:=M3Pointcap.exists_nonzero_coord hq
  have hLI:LinearIndependent K (fun i:{j // j∈G}=>T.W i.val):=(exact_old_W_bank730 h t b ht hb G hG hG3).2
  have hNo:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3:=by
    intro he
    have hAtom:CAtom T.rotate (activeSlice T.rotate (Matrix.vecMulVec q p)):=⟨he,q,p,hq,hp,rfl⟩
    have hx:X∈activeSlice T.rotate (Matrix.vecMulVec q p):=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change T.alpha (Matrix.vecMulVec q p) X≠0
      rw [hα]
      exact one_ne_zero
    rcases hOnly _ hAtom with h0|h1
    · exact hX0 (h0 ▸ hx)
    · exact hX1 (h1 ▸ hx)
  exact projected_all_zero_impossible730 h q p j0 G O hd X hj0 hq hp hVX hsup hLI
    (fun i hi=>(projectedWord730_zero_iff T q p j0 hj0 i).mpr (Or.inl (hzero i hi))) hNo

#print axioms one_miss_selector_impossible
end M3OneMiss
