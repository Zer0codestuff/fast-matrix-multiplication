import RawStation730
import AtomReciprocity
/-! An explicitly ordered actual station gives a complete reciprocal
physical frame, including nonzero literal factors and independence. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure HeldTriple730 (T:Tape730 (K:=K)) (a r:Fin 3→K) (idx:Fin 3→Fin 21) where
  b : Fin 3→Fin 3→K
  d : Fin 3→Fin 3→K
  hU : ∀j,T.U (idx j)=Matrix.vecMulVec a (b j)
  hV : ∀j,T.V (idx j)=Matrix.vecMulVec (d j) r
  bNZ : ∀j,b j≠0
  dNZ : ∀j,d j≠0
  cross : ∀i j,i≠j→dotProduct (d i) (b j)=0
  own : ∀i,dotProduct (d i) (b i)≠0
  bLI : LinearIndependent K b
  dLI : LinearIndependent K d

theorem held_reciprocal_independent730 {J P:Type*} [Fintype J] [Fintype P]
    [DecidableEq J] (b d:J→P→K)
    (hcross:∀i j,i≠j→dotProduct (d i) (b j)=0)
    (hown:∀i,dotProduct (d i) (b i)≠0):LinearIndependent K d:=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hh:=congrArg (dotLin (b j)) hc
  rw [map_sum,map_zero] at hh
  simp_rw [map_smul] at hh
  have he:∑ i,c i • dotLin (b j) (d i)=c j • dotLin (b j) (d j):=by
    apply Finset.sum_eq_single j
    · intro i hi hne
      change c i • dotProduct (b j) (d i)=0
      rw [dotProduct_comm,hcross i j hne,smul_zero]
    · simp
  rw [he] at hh
  change c j*dotProduct (b j) (d j)=0 at hh
  rw [dotProduct_comm] at hh
  exact (mul_eq_zero.mp hh).resolve_right (hown j)

theorem heldTriple730_exists {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (idx:Fin 3→Fin 21) (hinj:Function.Injective idx)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hidx:∀j,idx j∈activeSlice T (Matrix.vecMulVec a r)):
    Nonempty (HeldTriple730 T a r idx):=by
  classical
  obtain ⟨b0,d0,hbd,hrec⟩:=rankOne_support3_reciprocal h a r ha hr (by simp) h3
  let f:Fin 3→{i // i∈activeSlice T (Matrix.vecMulVec a r)}:=fun j=>⟨idx j,hidx j⟩
  let b:=b0 ∘ f
  let d:=d0 ∘ f
  have hγ:∀i,T.gamma (Matrix.vecMulVec a r) (idx i)≠0:=by
    intro i
    simpa [activeSlice] using hidx i
  have hcross:∀i j,i≠j→dotProduct (d i) (b j)=0:=by
    intro i j hij
    have hne:f i≠f j:=fun he=>hij (hinj (congrArg (fun x:{i // i∈activeSlice T (Matrix.vecMulVec a r)}=>x.val) he))
    have hh:=hrec (f i) (f j)
    rw [if_neg hne] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hγ i)
  have hown:∀i,dotProduct (d i) (b i)≠0:=by
    intro i hz
    have hh:=hrec (f i) (f i)
    rw [if_pos rfl] at hh
    change T.gamma (Matrix.vecMulVec a r) (idx i)*dotProduct (d i) (b i)=1 at hh
    rw [hz,mul_zero] at hh
    exact zero_ne_one hh
  have hb:∀i,b i≠0:=by intro i he;exact hown i (by simp [he])
  have hd:∀i,d i≠0:=by intro i he;exact hown i (by simp [he])
  have hdl:=held_reciprocal_independent730 b d hcross hown
  have hbl:=held_reciprocal_independent730 d b (fun i j he=>by rw [dotProduct_comm];exact hcross j i (Ne.symm he))
    (fun i=>by rw [dotProduct_comm];exact hown i)
  exact ⟨⟨b,d,fun i=>(hbd (f i)).1,fun i=>(hbd (f i)).2,hb,hd,hcross,hown,hbl,hdl⟩⟩

#print axioms held_reciprocal_independent730
#print axioms heldTriple730_exists
end M3Low223
