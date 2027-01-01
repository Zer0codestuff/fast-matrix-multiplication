import OddOrientations
import OddGrowthOffTerminal

/-! All six old-axis physical planes contain precisely their six
station labels. This statement transports the same unconditional
plane exclusion through actual cyclic/reflected normal charts. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddAunion:Finset (Fin 21):=oddSetsA 0∪oddSetsA 1
def oddCunion:Finset (Fin 21):=oddSetsC 0∪oddSetsC 1

theorem odd_W_old_axes_exact666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6) (i:Fin 21):
    wRow R.T (basisE 2) i=0↔i∈oddBunion:=by
  classical
  let L:=Finset.univ.filter (fun i=>wRow R.T (basisE 2) i=0)
  have hB (j:Fin 2):oddSetsB j⊆L:=by
    intro k hk
    have hh:=rankOne_support3_bank R.exact.rotate.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
      (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.B3 j)
    rw [R.Beq] at hh
    have hW:R.T.W k∈pointBank (basisE (oldAxis j)):=hh ▸ activeU_mem R.T.rotate.rotate _ k hk
    obtain ⟨v,hv⟩:=pointBank_outer_exists (basisE (oldAxis j)) (R.T.W k) hW
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [wRow,hv,Matrix.vecMul_vecMulVec]
    have h0:dotProduct (basisE (2:Fin 3):V) (basisE (oldAxis j))=0:=by
      fin_cases j <;> simp [basisE,dotProduct,oldAxis]
    rw [h0,zero_smul]
  have hsub:oddBunion⊆L:=oddBunion_subset666 L hB
  have he:∀i∈L,wRow R.T (basisE 2) i=0:=fun i hi=>(Finset.mem_filter.mp hi).2
  have hker:Module.finrank K (dotLin (basisE (2:Fin 3):V)).ker=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin (basisE (2:Fin 3):V))
      (fun he=>oddBasisNZ 2 (dotLin_injective (he.trans ((map_zero (dotLin : V→ₗ[K] Module.Dual K V)).symm))))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hup:=exact_plane_capacity8 R.exact.rotate.rotate (by simp) _ hker L
    (fun i hi=>(wRow_eq_zero_iff R.T (basisE 2) i).mp (he i hi))
  have hl:=Finset.card_le_card hsub
  rw [oddBunion_card666] at hl
  have h6:L.card=6:=by
    by_contra hn
    by_cases h8:L.card=8
    · exact odd_old_axis_W_plane8_impossible666 R L h8 hB he
    · have h7:L.card=7:=by omega
      exact odd_old_axis_W_plane7_impossible666 R hmax L h7 hB he
  have hEq:oddBunion=L:=Finset.eq_of_subset_of_card_le hsub (by rw [h6,oddBunion_card666])
  rw [hEq]
  simp [L]

private theorem map_union_cycleB:(oddCunion.map oddCyclePerm666.symm.toEmbedding)=oddBunion:=by
  rw [oddCunion,Finset.map_union,cycle_setsB666,cycle_setsB666]
  rfl
private theorem map_union_cycleC:(oddAunion.map oddCyclePerm666.symm.toEmbedding)=oddCunion:=by
  rw [oddAunion,Finset.map_union,cycle_setsC666,cycle_setsC666]
  rfl
private theorem map_union_mirrorB:(oddBunion.map oddMirrorPerm666.symm.toEmbedding)=oddBunion:=by
  have he:(oddSetsB 0).map oddMirrorPerm666.symm.toEmbedding=oddSetsB 1:=mirror_setsB666 1
  have hf:(oddSetsB 1).map oddMirrorPerm666.symm.toEmbedding=oddSetsB 0:=mirror_setsB666 0
  rw [oddBunion,Finset.map_union,he,hf,Finset.union_comm]
private theorem map_union_mirrorA:(oddCunion.map oddMirrorPerm666.symm.toEmbedding)=oddAunion:=by
  have he:(oddSetsC 0).map oddMirrorPerm666.symm.toEmbedding=oddSetsA 1:=mirror_setsA666 1
  have hf:(oddSetsC 1).map oddMirrorPerm666.symm.toEmbedding=oddSetsA 0:=mirror_setsA666 0
  rw [oddCunion,Finset.map_union,he,hf,Finset.union_comm]
  rfl
private theorem map_union_mirrorC:(oddAunion.map oddMirrorPerm666.symm.toEmbedding)=oddCunion:=by
  have he:(oddSetsA 0).map oddMirrorPerm666.symm.toEmbedding=oddSetsC 1:=mirror_setsC666 1
  have hf:(oddSetsA 1).map oddMirrorPerm666.symm.toEmbedding=oddSetsC 0:=mirror_setsC666 0
  rw [oddAunion,Finset.map_union,he,hf,Finset.union_comm]
  rfl

theorem map_symm_mem666 (e:Equiv.Perm (Fin 21)) (A:Finset (Fin 21)) (i:Fin 21):
    e.symm i∈A.map e.symm.toEmbedding↔i∈A:=by simp

theorem odd_U_old_axes_exact666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6) (i:Fin 21):
    wRow R.T.rotate (basisE 2) i=0↔i∈oddCunion:=by
  have he:=odd_W_old_axes_exact666 R.cycle hmax (oddCyclePerm666.symm i)
  change Matrix.vecMul (basisE 2) (R.T.U (oddCyclePerm666 (oddCyclePerm666.symm i)))=0↔_ at he
  rw [Equiv.apply_symm_apply,←map_union_cycleB,map_symm_mem666] at he
  exact he

theorem odd_V_old_axes_exact666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6) (i:Fin 21):
    wRow R.T.rotate.rotate (basisE 2) i=0↔i∈oddAunion:=by
  have he:=odd_U_old_axes_exact666 R.cycle hmax (oddCyclePerm666.symm i)
  change Matrix.vecMul (basisE 2) (R.T.V (oddCyclePerm666 (oddCyclePerm666.symm i)))=0↔_ at he
  rw [Equiv.apply_symm_apply,←map_union_cycleC,map_symm_mem666] at he
  exact he

structure OddSixAxes666 (R:NormalOdd666 K) where
  Urow : ∀i,wRow R.T.rotate (basisE 2) i=0↔i∈oddCunion
  Vrow : ∀i,wRow R.T.rotate.rotate (basisE 2) i=0↔i∈oddAunion
  Wrow : ∀i,wRow R.T (basisE 2) i=0↔i∈oddBunion
  Ucol : ∀i,(R.T.U i).mulVec (basisE 2)=0↔i∈oddBunion
  Vcol : ∀i,(R.T.V i).mulVec (basisE 2)=0↔i∈oddCunion
  Wcol : ∀i,(R.T.W i).mulVec (basisE 2)=0↔i∈oddAunion

theorem vecMul_transpose666 (M:Matrix (Fin 3) (Fin 3) K) (v:V):Matrix.vecMul v M.transpose=M.mulVec v:=by
  funext i
  simp [Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm]

theorem exact_old_six_axes666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6):Nonempty (OddSixAxes666 R):=by
  refine ⟨⟨fun i=>odd_U_old_axes_exact666 R hmax i,fun i=>odd_V_old_axes_exact666 R hmax i,
    fun i=>odd_W_old_axes_exact666 R hmax i,?_,?_,?_⟩⟩
  · intro i
    have he:=odd_W_old_axes_exact666 R.mirror hmax (oddMirrorPerm666.symm i)
    change Matrix.vecMul (basisE 2) (R.T.U (oddMirrorPerm666 (oddMirrorPerm666.symm i))).transpose=0↔_ at he
    rw [Equiv.apply_symm_apply,vecMul_transpose666,←map_union_mirrorB,map_symm_mem666] at he
    exact he
  · intro i
    have he:=odd_V_old_axes_exact666 R.mirror hmax (oddMirrorPerm666.symm i)
    change Matrix.vecMul (basisE 2) (R.T.V (oddMirrorPerm666 (oddMirrorPerm666.symm i))).transpose=0↔_ at he
    rw [Equiv.apply_symm_apply,vecMul_transpose666,←map_union_mirrorA,map_symm_mem666] at he
    exact he
  · intro i
    have he:=odd_U_old_axes_exact666 R.mirror hmax (oddMirrorPerm666.symm i)
    change Matrix.vecMul (basisE 2) (R.T.W (oddMirrorPerm666 (oddMirrorPerm666.symm i))).transpose=0↔_ at he
    rw [Equiv.apply_symm_apply,vecMul_transpose666,←map_union_mirrorC,map_symm_mem666] at he
    exact he

#print axioms odd_W_old_axes_exact666
#print axioms odd_U_old_axes_exact666
#print axioms odd_V_old_axes_exact666
#print axioms exact_old_six_axes666
end M3Odd222
