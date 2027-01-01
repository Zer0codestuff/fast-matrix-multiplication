import OddFrameZeroRow

/-! Native old-A word over an exterior: all exterior old-A terms
share the same physical W row. A generic one-column C test activates
all of them, yet their weighted V sum belongs to the plane-normal row
bank. In particular a singleton is in Z, and for a pair either both
are in Z or neither is. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem oldA_exterior_word666 {T:Tape} (h:T.BrentExact)
    (q p r:V) (hq:q≠0) (hp:p≠0)
    (G I₀:Finset (Fin 21)) (hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G) (h3:G.card=3)
    (hplane:∀i∈I₀,wRow T r i=0) (hn:∀i∈Finset.univ\I₀,wRow T r i≠0):
    ∃c:Fin 21→K,(∀i∈G\I₀,c i≠0)∧∑i∈G\I₀,c i•T.V i∈rowOnlyBank (K∙r):=by
  classical
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hp
  let x:V:=Pi.single j 1
  have hx:dotProduct p x≠0:=by simpa [x,dotProduct_comm,single_dotProduct] using hj
  let A:=Matrix.vecMulVec q p
  let C:=Matrix.vecMulVec x r
  let c:Fin 21→K:=fun i=>T.gamma C i*T.alpha A i
  have hNZ:∀i∈G\I₀,c i≠0:=by
    intro i hi
    have hiG:i∈activeSlice T.rotate A:=by rw [hG];exact (Finset.mem_sdiff.mp hi).1
    have hα:T.alpha A i≠0:=by simpa [activeSlice,MatrixTape.alpha] using hiG
    obtain ⟨t,ht⟩:=atom_held_right_dyad h.rotate q p hq hp (by change (activeSlice T.rotate A).card=3;rwa [hG]) i hiG
    have hw:wRow T r i=dotProduct r t•p:=wRow_outer _ _ _ _ _ ht
    have htr:dotProduct r t≠0:=by
      intro he
      exact hn i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩) (by rw [hw,he,zero_smul])
    have hγ:T.gamma C i≠0:=by
      rw [gamma_outer_wRow,hw,smul_dotProduct]
      exact smul_ne_zero htr hx
    exact mul_ne_zero hγ hα
  have hzero:∀i∉G\I₀,c i•T.V i=0:=by
    intro i hi
    by_cases hiG:i∈G
    · have hi₀:i∈I₀:=by by_contra hn';exact hi (Finset.mem_sdiff.mpr ⟨hiG,hn'⟩)
      have hg:T.gamma C i=0:=by rw [gamma_outer_wRow,hplane i hi₀,zero_dotProduct]
      simp [c,hg]
    · have ha:T.alpha A i=0:=by
        have he:i∉activeSlice T.rotate A:=by rwa [hG]
        simpa [activeSlice,MatrixTape.alpha] using he
      simp [c,ha]
  have he:∑ i:Fin 21,c i•T.V i=A*C:=by
    exact h.rotate.mul_cycleCB A C
  have hsum:∑i∈G\I₀,c i•T.V i=A*C:=by
    rw [←he]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>hzero i hi)
  have hAC:A*C∈rowOnlyBank (K∙r):=by
    dsimp [A,C]
    rw [Matrix.vecMulVec_mul_vecMulVec]
    intro p
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact ⟨c,hNZ,hsum.symm ▸ hAC⟩

theorem singleton_exterior_Z666 {T:Tape} (h:T.BrentExact)
    (q p r:V) (hq:q≠0) (hp:p≠0)
    (G I₀:Finset (Fin 21)) (hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G) (h3:G.card=3)
    (hplane:∀i∈I₀,wRow T r i=0) (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (i:Fin 21) (he:G\I₀={i}):T.V i∈rowOnlyBank (K∙r):=by
  classical
  obtain ⟨c,hc,hsum⟩:=oldA_exterior_word666 h q p r hq hp G I₀ hG h3 hplane hn
  have hi:i∈G\I₀:=by rw [he];simp
  rw [he,Finset.sum_singleton] at hsum
  exact (Submodule.smul_mem_iff _ (hc i hi)).mp hsum

theorem pair_exterior_Z_iff666 {T:Tape} (h:T.BrentExact)
    (q p r:V) (hq:q≠0) (hp:p≠0)
    (G I₀:Finset (Fin 21)) (hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G) (h3:G.card=3)
    (hplane:∀i∈I₀,wRow T r i=0) (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (i j:Fin 21) (hij:i≠j) (he:G\I₀={i,j}):
    T.V i∈rowOnlyBank (K∙r)↔T.V j∈rowOnlyBank (K∙r):=by
  classical
  obtain ⟨c,hc,hsum⟩:=oldA_exterior_word666 h q p r hq hp G I₀ hG h3 hplane hn
  have hi:i∈G\I₀:=by rw [he];simp
  have hj:j∈G\I₀:=by rw [he];simp
  rw [he,Finset.sum_pair hij] at hsum
  constructor
  · intro hm
    have hm':=Submodule.sub_mem _ hsum (Submodule.smul_mem _ (c i) hm)
    rw [add_sub_cancel_left] at hm'
    exact (Submodule.smul_mem_iff _ (hc j hj)).mp hm'
  · intro hm
    have hm':=Submodule.sub_mem _ hsum (Submodule.smul_mem _ (c j) hm)
    rw [add_sub_cancel_right] at hm'
    exact (Submodule.smul_mem_iff _ (hc i hi)).mp hm'

#print axioms oldA_exterior_word666
#print axioms singleton_exterior_Z666
#print axioms pair_exterior_Z_iff666
end M3Odd222
