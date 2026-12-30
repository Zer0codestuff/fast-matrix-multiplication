import OneMissSix
import RawStation730

/-! Move the literal support incidence to Fin 21 only to reuse the
already verified exact-six abstract code theorem. No selected label
is lost or guessed by this equivalence. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def map21 (e:Fin 21≃I) (G:Finset I):Finset (Fin 21):=G.map e.symm.toEmbedding

@[simp] theorem mem_map21 (e:Fin 21≃I) (G:Finset I) (i:Fin 21):
    i∈map21 e G↔e i∈G:=by
  constructor
  · intro hi
    obtain ⟨j,hj,hje⟩:=Finset.mem_map.mp hi
    have he:e.symm j=i:=hje
    rw [←he];simpa using hj
  · intro hi
    exact Finset.mem_map.mpr ⟨e i,hi,by simp⟩

@[simp] theorem card_map21 (e:Fin 21≃I) (G:Finset I):
    (map21 e G).card=G.card:=by simp [map21]

theorem disjoint_map21 (e:Fin 21≃I) (G H:Finset I) (hd:Disjoint G H):
    Disjoint (map21 e G) (map21 e H):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp hd ((mem_map21 e G i).mp hi) ((mem_map21 e H i).mp hj)

namespace OneMissStations

noncomputable def reindex21 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (e:Fin 21≃I):OneMissStations (reindex730 e T) := by
  classical
  refine {
    q:=D.q,p:=D.p,t:=D.t,b:=D.b,a:=D.a,r:=D.r
    A:=fun j=>map21 e (D.A j)
    B:=fun j=>map21 e (D.B j)
    C:=fun j=>map21 e (D.C j)
    qNZ:=D.qNZ,pNZ:=D.pNZ,tNZ:=D.tNZ,bNZ:=D.bNZ,aNZ:=D.aNZ,rNZ:=D.rNZ
    Aeq:=?_,Beq:=?_,Ceq:=?_
    Acard:=fun j=>(card_map21 e (D.A j)).trans (D.Acard j)
    Bcard:=fun j=>(card_map21 e (D.B j)).trans (D.Bcard j)
    Ccard:=fun j=>(card_map21 e (D.C j)).trans (D.Ccard j)
    Acover:=?_,Bcover:=?_
    Cdisjoint:=fun j k h=>disjoint_map21 e (D.C j) (D.C k) (D.Cdisjoint j k h)
    Arows:=D.Arows }
  · intro j
    change activeSlice (reindex730 e T.rotate) (Matrix.vecMulVec (D.q j) (D.p j))=_
    rw [reindex730_activeSlice,D.Aeq] <;> rfl
  · intro j
    change activeSlice (reindex730 e T.rotate.rotate) (Matrix.vecMulVec (D.t j) (D.b j))=_
    rw [reindex730_activeSlice,D.Beq] <;> rfl
  · intro j
    rw [reindex730_activeSlice,D.Ceq] <;> rfl
  · intro H hH
    change CAtom (reindex730 e T.rotate) H at hH
    obtain ⟨G,hG,hHG⟩:=reindex730_atom_backward e T.rotate H hH
    rcases D.Acover G hG with h|h
    · exact Or.inl (hHG.trans (congrArg (map21 e) h))
    · exact Or.inr (hHG.trans (congrArg (map21 e) h))
  · intro H hH
    change CAtom (reindex730 e T.rotate.rotate) H at hH
    obtain ⟨G,hG,hHG⟩:=reindex730_atom_backward e T.rotate.rotate H hH
    rcases D.Bcover G hG with h|h
    · exact Or.inl (hHG.trans (congrArg (map21 e) h))
    · exact Or.inr (hHG.trans (congrArg (map21 e) h))

end OneMissStations

namespace OneMissIncidence

noncomputable def reindex21 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D) (e:Fin 21≃I):OneMissIncidence (D.reindex21 e) := by
  classical
  let A:=D.reindex21 e
  have hA(j:Fin 2):A.A j=map21 e (D.A j):=rfl
  have hB(j:Fin 2):A.B j=map21 e (D.B j):=rfl
  have hC(j:Fin 3):A.C j=map21 e (D.C j):=rfl
  refine {
    c:=J.c,I₆:=map21 e J.I₆,I₆card:=(card_map21 e J.I₆).trans J.I₆card
    I₆zero:=?_,missed:=?_,
    missDisjoint:=disjoint_map21 e (D.B 0) (D.C J.c) J.missDisjoint
    otherHit:=?_
    missA1:=disjoint_map21 e (D.B 0) (D.A 1) J.missA1
    extras:=?_
    e:=e.symm J.e,f:=e.symm J.f,efNe:=fun he=>J.efNe (e.symm.injective he)
    ePlane:=?_,fPlane:=?_,eA1:=?_,fA1:=?_
    X:=e.symm J.X,Xold:=?_,XnotA0:=?_,XnotA1:=?_
    y:=fun j=>e.symm (J.y j),cy:=J.cy,yNe:=fun he=>J.yNe (e.symm.injective he)
    yOther:=?_,yC:=?_,cyNe:=J.cyNe,yOutside:=?_,Cinside:=?_ }
  · intro i hi
    change wRow T (D.r J.c) (e i)=0
    exact J.I₆zero (e i) ((mem_map21 e J.I₆ i).mp hi)
  · intro i hi
    exact (mem_map21 e J.I₆ i).mpr (J.missed ((mem_map21 e (D.B 0) i).mp hi))
  · obtain ⟨i,hi⟩:=J.otherHit
    refine ⟨e.symm i,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply (mem_map21 e (D.C J.c) _).mpr
      simpa using (Finset.mem_inter.mp hi).1
    · apply (mem_map21 e (D.B 1) _).mpr
      simpa using (Finset.mem_inter.mp hi).2
  · intro i hi
    change i∈map21 e J.I₆\map21 e (D.B 0) at hi
    change i∈map21 e (D.A 0)∨i∈map21 e (D.A 1)
    simp only [Finset.mem_sdiff,mem_map21] at hi ⊢
    exact J.extras (e i) (Finset.mem_sdiff.mpr hi)
  · change e.symm J.e∈map21 e J.I₆\map21 e (D.B 0)
    simpa [mem_map21] using J.ePlane
  · change e.symm J.f∈map21 e J.I₆\map21 e (D.B 0)
    simpa [mem_map21] using J.fPlane
  · change e.symm J.e∈map21 e (D.A 1)
    simpa using J.eA1
  · change e.symm J.f∈map21 e (D.A 1)
    simpa using J.fA1
  · change e.symm J.X∈map21 e (D.C J.c)
    simpa using J.Xold
  · change e.symm J.X∉map21 e (D.A 0)
    simpa using J.XnotA0
  · change e.symm J.X∉map21 e (D.A 1)
    simpa using J.XnotA1
  · intro j
    change e.symm (J.y j)∈map21 e (D.B 1)
    simpa using J.yOther j
  · intro j
    change e.symm (J.y j)∈map21 e (D.C (J.cy j))
    simpa using J.yC j
  · intro j
    change e.symm (J.y j)∉map21 e J.I₆∧e.symm (J.y j)∉map21 e (D.C J.c)
    simpa using J.yOutside j
  · intro j
    obtain ⟨i,hi⟩:=J.Cinside j
    refine ⟨e.symm i,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply (mem_map21 e (D.C (J.cy j)) _).mpr
      simpa using (Finset.mem_inter.mp hi).1
    · apply (mem_map21 e J.I₆ _).mpr
      simpa using (Finset.mem_inter.mp hi).2

end OneMissIncidence

theorem one_miss_any_index_impossible
    {T:Tape} (h:T.BrentExact) (hI:Fintype.card I=21)
    {D:OneMissStations T} (J:OneMissIncidence D):False:=by
  classical
  let e:Fin 21≃I:=(Fintype.equivFinOfCardEq hI).symm
  exact one_miss_local_impossible (reindex730_exact h e) (J.reindex21 e)

#print axioms map21
#print axioms mem_map21
#print axioms OneMissStations.reindex21
#print axioms OneMissIncidence.reindex21
#print axioms one_miss_any_index_impossible
end M3OneMiss
