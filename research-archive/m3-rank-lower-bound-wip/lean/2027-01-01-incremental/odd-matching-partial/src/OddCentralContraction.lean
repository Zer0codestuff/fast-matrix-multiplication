import OddExactSix
import TwinSandwich

/-! Native central-column/row contraction of the exact 12+9 chart.
The nine unassigned literal U factors span precisely the annihilator
of the two old A tests, because every centrally projected known term
is either zero or proportional to its old A test. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddUnknown666:Finset (Fin 21):={12,13,14,15,16,17,18,19,20}

theorem oddUnknown_card666:oddUnknown666.card=9:=by decide
theorem oddUnknown_coverage666 (i:Fin 21):i∈oddUnknown666∨i∈oddBunion∨i∈oddCunion∨i=6∨i=7:=by fin_cases i <;> decide
theorem unknown_not_A666 (i:Fin 21) (hi:i∈oddUnknown666) (j:Fin 2):i∉oddSetsA j:=by fin_cases j <;> fin_cases i <;> simp [oddUnknown666,oddSetsA] at hi ⊢

def oldATest666 (j:Fin 2):M:=Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))

theorem oldATest_independent666:LinearIndependent K (oldATest666 (K:=K)):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_two] at hc
  have h0:=congrArg (fun A:M=>A 0 1) hc
  have h1:=congrArg (fun A:M=>A 1 0) hc
  fin_cases j
  · simpa [oldATest666,oldAxis,oppositeAxis,basisE,Matrix.vecMulVec_apply] using h0
  · simpa [oldATest666,oldAxis,oppositeAxis,basisE,Matrix.vecMulVec_apply] using h1

theorem central_alpha_native666 {T:Tape} (h:T.BrentExact) (A:M):
    (∑i:Fin 21,T.alpha A i • Matrix.vecMulVec ((T.V i).mulVec (basisE 2)) (wRow T (basisE 2) i))=A:=by
  have hdot:dotProduct (basisE (2:Fin 3):V) (basisE 2)=1:=by simp [basisE,dotProduct]
  exact native_sandwich h.rotate.rotate A (basisE 2) (basisE 2) hdot

theorem oldA_center_dyad666 (R:NormalOdd666 K) (j:Fin 2) (i:Fin 21) (hi:i∈oddSetsA j):
    Matrix.vecMulVec ((R.T.V i).mulVec (basisE 2)) (wRow R.T (basisE 2) i)∈K∙oldATest666 j:=by
  have hV:=rankOne_support3_bank R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.A3 j)
  rw [R.Aeq] at hV
  have hVm:R.T.V i∈pointBank (basisE (oldAxis j)):=hV ▸ activeU_mem R.T.rotate _ i hi
  obtain ⟨v,hv⟩:=pointBank_outer_exists (basisE (oldAxis j)) (R.T.V i) hVm
  obtain ⟨w,hw⟩:=atom_held_right_dyad R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (R.A3 j) i (by change i∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))); rw [R.Aeq]; exact hi)
  change R.T.W i=Matrix.vecMulVec w (basisE (oppositeAxis j)) at hw
  rw [hv,Matrix.vecMulVec_mulVec,wRow,hw,Matrix.vecMul_vecMulVec]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨dotProduct v (basisE 2)*dotProduct (basisE 2) w,?_⟩
  ext p q
  simp [oldATest666,Matrix.vecMulVec_apply] <;> ring

def unknownNormalU666 (T:Tape):Submodule K M:=
  (activeU T oddUnknown666).dualAnnihilator.comap (traceLinearMap:M→ₗ[K]Module.Dual K M)

theorem unknown_normal_U_eq666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    unknownNormalU666 R.T=Submodule.span K (Set.range (oldATest666 (K:=K))) :=by
  classical
  let T:=R.T
  let H:=Submodule.span K (Set.range (oldATest666 (K:=K)))
  apply le_antisymm
  · intro A hA
    rw [←central_alpha_native666 R.exact A]
    apply Submodule.sum_mem
    intro i _
    rcases oddUnknown_coverage666 i with hN|hB|hC|h6|h7
    · have hzero:T.alpha A i=0:=(Submodule.mem_dualAnnihilator _).mp hA _ (activeU_mem T _ i hN)
      rw [hzero,zero_smul]
      exact Submodule.zero_mem _
    · rw [(D.Wrow i).mpr hB,Matrix.vecMulVec_zero,smul_zero]
      exact Submodule.zero_mem _
    · rw [(D.Vcol i).mpr hC,Matrix.zero_vecMulVec,smul_zero]
      exact Submodule.zero_mem _
    · subst i
      exact Submodule.smul_mem _ _ ((show K∙oldATest666 (K:=K) 0≤H from
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0,rfl⟩))
          (oldA_center_dyad666 R 0 6 (by decide)))
    · subst i
      exact Submodule.smul_mem _ _ ((show K∙oldATest666 (K:=K) 1≤H from
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨1,rfl⟩))
          (oldA_center_dyad666 R 1 7 (by decide)))
  · apply Submodule.span_le.mpr
    rintro A ⟨j,rfl⟩
    change traceLinearMap (oldATest666 j)∈(activeU R.T oddUnknown666).dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro U hU
    have hsub:activeU T oddUnknown666≤ (traceLinearMap (oldATest666 j)).ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      change T.alpha (oldATest666 j) i=0
      have hh:i.val∉activeSlice T.rotate (oldATest666 j):=by
        change i.val∉activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))
        rw [R.Aeq]
        exact unknown_not_A666 _ i.property j
      simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hh
      exact hh
    exact LinearMap.mem_ker.mp (hsub hU)

theorem unknown_U_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    Module.finrank K (activeU R.T oddUnknown666)=7:=by
  classical
  let E:=unknownNormalU666 R.T
  have he:Module.finrank K E=2:=by
    change Module.finrank K (unknownNormalU666 R.T)=2
    rw [unknown_normal_U_eq666 R D,finrank_span_eq_card oldATest_independent666,Fintype.card_fin]
  have hmap:E.map traceLinearMap=(activeU R.T oddUnknown666).dualAnnihilator:=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective];exact le_top)
  have heq:Module.finrank K E=Module.finrank K (activeU R.T oddUnknown666).dualAnnihilator:=by
    rw [←hmap]
    exact (Submodule.equivMapOfInjective traceLinearMap tracePairLin_injective E).finrank_eq
  have hsum:=Subspace.finrank_add_finrank_dualAnnihilator_eq (activeU R.T oddUnknown666)
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hsum
  omega

#print axioms central_alpha_native666
#print axioms unknown_normal_U_eq666
#print axioms unknown_U_rank666
end M3Odd222
