import OneMiss222Local
import OneMissReindex

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Low223 M3OneMiss M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace OneMiss222Data
noncomputable def reindex21 {T:Tape} (D:M3Single222.OneMiss222Data (K:=K) (I:=I) T) (e:Fin 21≃I):
    OneMiss222Data (reindex730 e T):=by
  classical
  refine {
    q:=D.toOneMiss222Stations.q,p:=D.toOneMiss222Stations.p,t:=D.toOneMiss222Stations.t,b:=D.toOneMiss222Stations.b,a:=D.toOneMiss222Stations.a,r:=D.toOneMiss222Stations.r
    A:=fun j=>map21 e (D.toOneMiss222Stations.A j),B:=fun j=>map21 e (D.toOneMiss222Stations.B j),C:=map21 e D.toOneMiss222Stations.C,I₆:=map21 e D.I₆
    qNZ:=D.toOneMiss222Stations.qNZ,pNZ:=D.toOneMiss222Stations.pNZ,tNZ:=D.toOneMiss222Stations.tNZ,bNZ:=D.toOneMiss222Stations.bNZ,aNZ:=D.toOneMiss222Stations.aNZ,rNZ:=D.toOneMiss222Stations.rNZ
    Aeq:=?_,Beq:=?_,Ceq:=?_
    Acard:=fun j=>(card_map21 e (D.toOneMiss222Stations.A j)).trans (D.toOneMiss222Stations.Acard j)
    Bcard:=fun j=>(card_map21 e (D.toOneMiss222Stations.B j)).trans (D.toOneMiss222Stations.Bcard j)
    Ccard:=(card_map21 e D.toOneMiss222Stations.C).trans D.toOneMiss222Stations.Ccard
    Acover:=?_,Bcover:=?_
    Adisjoint:=disjoint_map21 e (D.toOneMiss222Stations.A 0) (D.toOneMiss222Stations.A 1) D.toOneMiss222Stations.Adisjoint
    Bdisjoint:=disjoint_map21 e (D.toOneMiss222Stations.B 0) (D.toOneMiss222Stations.B 1) D.toOneMiss222Stations.Bdisjoint
    Arows:=D.toOneMiss222Stations.Arows
    I₆card:=(card_map21 e D.I₆).trans D.I₆card,I₆zero:=?_,missed:=?_
    missDisjoint:=disjoint_map21 e (D.toOneMiss222Stations.B 0) D.toOneMiss222Stations.C D.missDisjoint
    otherHit:=?_
    missA1:=disjoint_map21 e (D.toOneMiss222Stations.B 0) (D.toOneMiss222Stations.A 1) D.missA1
    extras:=?_
    e:=e.symm D.e,f:=e.symm D.f,efNe:=fun he=>D.efNe (e.symm.injective he)
    ePlane:=?_,fPlane:=?_,eA1:=?_,fA1:=?_
    X:=e.symm D.X,Xold:=?_,XnotA0:=?_,XnotA1:=?_,Ameet:=?_ }
  · intro j
    change activeSlice (reindex730 e T.rotate) (Matrix.vecMulVec (D.toOneMiss222Stations.q j) (D.toOneMiss222Stations.p j))=_
    rw [reindex730_activeSlice,D.toOneMiss222Stations.Aeq] <;>rfl
  · intro j
    change activeSlice (reindex730 e T.rotate.rotate) (Matrix.vecMulVec (D.toOneMiss222Stations.t j) (D.toOneMiss222Stations.b j))=_
    rw [reindex730_activeSlice,D.toOneMiss222Stations.Beq] <;>rfl
  · rw [reindex730_activeSlice,D.toOneMiss222Stations.Ceq] <;>rfl
  · intro H hH
    change CAtom (reindex730 e T.rotate) H at hH
    obtain ⟨G,hG,hHG⟩:=reindex730_atom_backward e T.rotate H hH
    rcases D.toOneMiss222Stations.Acover G hG with h|h
    · exact Or.inl (hHG.trans (congrArg (map21 e) h))
    · exact Or.inr (hHG.trans (congrArg (map21 e) h))
  · intro H hH
    change CAtom (reindex730 e T.rotate.rotate) H at hH
    obtain ⟨G,hG,hHG⟩:=reindex730_atom_backward e T.rotate.rotate H hH
    rcases D.toOneMiss222Stations.Bcover G hG with h|h
    · exact Or.inl (hHG.trans (congrArg (map21 e) h))
    · exact Or.inr (hHG.trans (congrArg (map21 e) h))
  · intro i hi
    change wRow T D.toOneMiss222Stations.r (e i)=0
    exact D.I₆zero _ ((mem_map21 e D.I₆ i).mp hi)
  · intro i hi
    exact (mem_map21 e D.I₆ i).mpr (D.missed ((mem_map21 e (D.toOneMiss222Stations.B 0) i).mp hi))
  · obtain ⟨i,hi⟩:=D.otherHit
    refine ⟨e.symm i,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply (mem_map21 e D.toOneMiss222Stations.C _).mpr
      simpa using (Finset.mem_inter.mp hi).1
    · apply (mem_map21 e (D.toOneMiss222Stations.B 1) _).mpr
      simpa using (Finset.mem_inter.mp hi).2
  · intro i hi
    change i∈map21 e D.I₆\map21 e (D.toOneMiss222Stations.B 0) at hi
    change i∈map21 e (D.toOneMiss222Stations.A 0)∨i∈map21 e (D.toOneMiss222Stations.A 1)
    simp only [Finset.mem_sdiff,mem_map21] at hi ⊢
    exact D.extras (e i) (Finset.mem_sdiff.mpr hi)
  · change e.symm D.e∈map21 e D.I₆\map21 e (D.toOneMiss222Stations.B 0)
    simpa [mem_map21] using D.ePlane
  · change e.symm D.f∈map21 e D.I₆\map21 e (D.toOneMiss222Stations.B 0)
    simpa [mem_map21] using D.fPlane
  · change e.symm D.e∈map21 e (D.toOneMiss222Stations.A 1)
    simpa using D.eA1
  · change e.symm D.f∈map21 e (D.toOneMiss222Stations.A 1)
    simpa using D.fA1
  · change e.symm D.X∈map21 e D.toOneMiss222Stations.C
    simpa using D.Xold
  · change e.symm D.X∉map21 e (D.toOneMiss222Stations.A 0)
    simpa using D.XnotA0
  · change e.symm D.X∉map21 e (D.toOneMiss222Stations.A 1)
    simpa using D.XnotA1
  · intro j
    obtain ⟨i,hi⟩:=D.Ameet j
    refine ⟨e.symm i,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply (mem_map21 e (D.toOneMiss222Stations.A j) _).mpr
      simpa using (Finset.mem_inter.mp hi).1
    · apply (mem_map21 e D.I₆ _).mpr
      simpa using (Finset.mem_inter.mp hi).2

end OneMiss222Data

theorem one_miss222_any_index_impossible {T:Tape} (h:T.BrentExact) (hI:Fintype.card I=21)
    (D:M3Single222.OneMiss222Data (K:=K) (I:=I) T):False:=by
  classical
  let e:Fin 21≃I:=(Fintype.equivFinOfCardEq hI).symm
  exact one_miss222_local_impossible (reindex730_exact h e) (D.reindex21 e)

#print axioms OneMiss222Data.reindex21
#print axioms one_miss222_any_index_impossible
end M3Single222
