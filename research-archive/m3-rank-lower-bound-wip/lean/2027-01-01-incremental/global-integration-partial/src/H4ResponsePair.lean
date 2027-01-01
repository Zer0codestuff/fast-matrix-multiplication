import SymbolicH4MatchedGauge
import HankelFourCommonBlock

/-! Project the four shifted pure-chain normals into the two
source-annihilating output probes. Active columns give affine
block pairs and the complete literal response span has rank ≤2. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def chainNormal (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (k j:Fin 2):MatThree F:=longPhysicalLin G (shortToLong k (if j=0 then shortPairVector c0 c1 else shortPairVector c1 c2))

theorem chainNormal_mem (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (h0:shortPairVector c0 c1∈ShortKernel r) (h1:shortPairVector c1 c2∈ShortKernel r) (k j:Fin 2):
    chainNormal r G c0 c1 c2 k j∈((movingHankel5 r).mulVecLin.ker.map (longPhysicalLin G)) := by
  refine ⟨_,shortToLong_hankel r k _ ?_,rfl⟩
  split_ifs <;> assumption

def chainResponsePair (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→F) (probe:Fin 2→Fin 3→F) (r:Fin 7→Fin 3→F)
    (G:MatThree F) (c0 c1 c2:Fin 3→F) (i:I):BlockPair F :=
  (fun p j=>probeLin probe ((T.V i*chainNormal r G c0 c1 c2 0 j*T.U i).mulVec eta) p,
   fun p j=>probeLin probe ((T.V i*chainNormal r G c0 c1 c2 1 j*T.U i).mulVec eta) p)

def responsePairEvaluation {d:Nat} (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N)
    (X:Fin 2→Fin 2→N): (Fin d×Fin 2→F)→ₗ[F]BlockPair F where
  toFun w:=(fun p j=>responseAtNormal N B (X 0 j) w p,fun p j=>responseAtNormal N B (X 1 j) w p)
  map_add' u v:=by apply Prod.ext <;> ext p j <;> simp only [map_add,Pi.add_apply,Prod.fst_add,Prod.snd_add] <;> rfl
  map_smul' c w:=by apply Prod.ext <;> ext p j <;> simp only [map_smul,Pi.smul_apply,RingHom.id_apply] <;> rfl

theorem chainResponsePair_cap
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (C:Fin 5→MatThree F) (hCI:LinearIndependent F C) (hCm:∀j,C j∈T.physicalE eta)
    (G:MatThree F) (r:Fin 7→Fin 3→F) (hC:∀j,G*C j=movingHankelFiveTests r j)
    (c0 c1 c2:Fin 3→F) (h0:shortPairVector c0 c1∈ShortKernel r) (h1:shortPairVector c1 c2∈ShortKernel r)
    (probe:Fin 2→Fin 3→F) (hProbe:∀j,dotProduct (probe j) eta=0):
    Module.finrank F (Submodule.span F (Set.range (chainResponsePair T eta probe r G c0 c1 c2)))≤2 := by
  let E:=Submodule.span F (Set.range C)
  have he:Module.finrank F E=5:=by rw [show E=Submodule.span F (Set.range C) from rfl,finrank_span_eq_card hCI,Fintype.card_fin]
  have hE:E≤T.physicalE eta:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hCm j)
  let H:=(movingHankel5 r).mulVecLin.ker
  let N:=H.map (longPhysicalLin G)
  have hN:∀X∈N,∀D∈E,tracePairLin D X=0:=by
    rintro X ⟨x,hx,rfl⟩ D hD
    exact longPhysical_normal_mem G r C hC x hx D hD
  let d:=Module.finrank F N
  let B:=Module.finBasisOfFinrankEq F N (rfl:Module.finrank F N=d)
  let X:Fin 2→Fin 2→N:=fun k j=>⟨chainNormal r G c0 c1 c2 k j,chainNormal_mem r G c0 c1 c2 h0 h1 k j⟩
  let f:=responsePairEvaluation N B X
  have hCap:=moving_response_column_cap T h hi eta heta E hE he N hN B probe hProbe
  have hEq:chainResponsePair T eta probe r G c0 c1 c2=f∘responseColumn T eta N B probe:=by
    funext i
    apply Prod.ext <;> ext p j <;>
      change _=responseAtNormal N B (X _ j) (responseColumn T eta N B probe i) p <;>
      rw [responseAtNormal_apply] <;> rfl
  rw [hEq,Set.range_comp,←Submodule.map_span]
  exact (Submodule.finrank_map_le _ _).trans hCap

/-- The actual matrix columns are exactly the two consecutive
linear combinations of the chain vectors. -/
theorem chain_normal_eval_formula (r:Fin 7→Fin 3→F) (G:MatThree F)
    (c0 c1 c2 u:Fin 3→F) (k j:Fin 2):
    (chainNormal r G c0 c1 c2 k j).mulVec u=
    let a:=G.mulVec u
    let c:=![c0,c1,c2]
    a (Fin.castLE (by decide:2≤3) k) • c (Fin.castLE (by decide:2≤3) j)+
      a ⟨k.val+1,by omega⟩ • c ⟨j.val+1,by omega⟩ := by
  change ((Matrix.of fun s p=>shortToLong k (if j=0 then shortPairVector c0 c1 else shortPairVector c1 c2) (p,s))*G).mulVec u=_
  rw [←Matrix.mulVec_mulVec]
  funext s
  fin_cases k <;> fin_cases j <;>
    simp [shortToLong,shortPairVector,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem chainResponsePair_blocks
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F) (probe:Fin 2→Fin 3→F)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F) (i:I):
    let a:=G.mulVec ((T.U i).mulVec eta)
    let m:=fun j:Fin 3=>probeLin probe ((T.V i).mulVec (![c0,c1,c2] j))
    let B0:=fun p j=>a 0*m (Fin.castLE (by decide:2≤3) j) p+a 1*m ⟨j.val+1,by omega⟩ p
    let B1:=fun p j=>a 1*m (Fin.castLE (by decide:2≤3) j) p+a 2*m ⟨j.val+1,by omega⟩ p
    chainResponsePair T eta probe r G c0 c1 c2 i=(B0,B1) := by
  apply Prod.ext
  · ext p j
    change probeLin probe ((T.V i*chainNormal r G c0 c1 c2 0 j*T.U i).mulVec eta) p=_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,chain_normal_eval_formula]
    simp [Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · ext p j
    change probeLin probe ((T.V i*chainNormal r G c0 c1 c2 1 j*T.U i).mulVec eta) p=_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,chain_normal_eval_formula]
    simp [Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem chainResponsePair_affine
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F) (probe:Fin 2→Fin 3→F)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F) (i:I) (sigma t:F)
    (hA:G.mulVec ((T.U i).mulVec eta)=sigma • affineQuad t):
    chainResponsePair T eta probe r G c0 c1 c2 i=
      affineBlockPair t (chainResponsePair T eta probe r G c0 c1 c2 i).1 := by
  obtain h:=chainResponsePair_blocks T eta probe r G c0 c1 c2 i
  rw [hA] at h
  rw [h]
  apply Prod.ext
  · rfl
  · ext p j
    simp [affineBlockPair,affineQuad,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    change _ = t * _
    ring

set_option pp.fullNames true
#print axioms chainNormal_mem
#print axioms chainResponsePair_cap
#print axioms chain_normal_eval_formula
#print axioms chainResponsePair_blocks
#print axioms chainResponsePair_affine
end M3Integration
