import TwinMatched
import RestrictedTape

/-! Exact native sandwich and two-station image bound. No chosen
compressed Mat2 gauge and no assumptions on unassigned labels. -/
open scoped Matrix BigOperators
namespace M3Twin
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem alpha_outer_coordinate (T:Tape) (w:Fin 3→K) (j:Fin 3) (i:I):
    T.alpha (Matrix.vecMulVec (Pi.single j (1:K)) w) i =
      (Matrix.vecMul w (T.U i)) j := by
  rw [alpha_outer_eval]
  have he:(T.U i).mulVec (Pi.single j (1:K))=(fun p=>T.U i p j):=by
    funext p
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  rw [he]
  rfl

theorem native_sandwich
    {T:Tape} (h:T.BrentExact) (B:Matrix (Fin 3) (Fin 3) K)
    (u w:Fin 3→K) (hw:dotProduct w u=1) :
    (∑ i, T.beta B i • Matrix.vecMulVec ((T.W i).mulVec u)
      (Matrix.vecMul w (T.U i)))=B := by
  classical
  ext s q
  let A:=Matrix.vecMulVec (Pi.single q (1:K)) w
  have he := congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>(rightApply u) M) (h.mul_eq A B)
  rw [map_sum] at he
  simp only [map_smul] at he
  have hright:(B*A).mulVec u=(fun s=>B s q):=by
    rw [←Matrix.mulVec_mulVec]
    have hAu:A.mulVec u=Pi.single q (1:K):=by
      simp [A,Matrix.vecMulVec_mulVec,hw]
    rw [hAu]
    funext s
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  change (∑ i,(T.alpha A i*T.beta B i) • ((T.W i).mulVec u))=(B*A).mulVec u at he
  rw [hright] at he
  have hh:=congrFun he s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  rw [←hh]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show T.alpha A i=(Matrix.vecMul w (T.U i)) q from alpha_outer_coordinate T w q i]
  ring

theorem point_column_mulVec_mem (t u:Fin 3→K) (W:Matrix (Fin 3) (Fin 3) K)
    (hW:W∈pointBank t) : W.mulVec u∈K∙t := by
  have he:W.mulVec u=∑ j,u j • (fun s=>W s j):=by
    funext s
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (hW j))

theorem point_row_vecMul_mem (b w:Fin 3→K) (U:Matrix (Fin 3) (Fin 3) K)
    (hU:U.transpose∈pointBank b) : Matrix.vecMul w U∈K∙b := by
  have he:Matrix.vecMul w U=∑ j,w j • (fun q=>U j q):=by
    funext q
    simp [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (hU j))

theorem sandwich_old_dyad (T:Tape) (i:I) (t b u w:Fin 3→K)
    (hW:T.W i∈pointBank t) (hU:(T.U i).transpose∈pointBank b) :
    Matrix.vecMulVec ((T.W i).mulVec u) (Matrix.vecMul w (T.U i))∈
      K∙Matrix.vecMulVec t b := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (point_column_mulVec_mem t u (T.W i) hW)
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (point_row_vecMul_mem b w (T.U i) hU)
  refine Submodule.mem_span_singleton.mpr ⟨c*d,?_⟩
  ext s q
  simp [←hc,←hd,Matrix.vecMulVec_apply] <;> ring

theorem annihilator_two_stations
    {T:Tape} (h:T.BrentExact)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:Module.finrank K E≤6)
    (u w:Fin 3→K) (hw:dotProduct w u=1)
    (t b:Fin 2→Fin 3→K)
    (hCond:∀ i:I,T.V i∈E ∨ Matrix.vecMul w (T.U i)=0 ∨
      ∃ j:Fin 2,T.W i∈pointBank (t j) ∧ (T.U i).transpose∈pointBank (b j)) :
    False := by
  classical
  let F:=Submodule.span K (Set.range (fun j:Fin 2=>Matrix.vecMulVec (t j) (b j)))
  have hF:Module.finrank K F≤2:=by
    simpa [F,Set.finrank] using (finrank_range_le_card (R:=K) (fun j:Fin 2=>Matrix.vecMulVec (t j) (b j)))
  have hN:=normalTests_finrank E
  simp only [Fintype.card_fin] at hN
  have hle:normalTests E≤F:=by
    intro B hB
    rw [←native_sandwich h B u w hw]
    apply Submodule.sum_mem
    intro i hi
    rcases hCond i with hV|hz|⟨j,hW,hU⟩
    · simp [T.beta_zero_of_normal E B hB i hV]
    · simp [hz]
    · apply Submodule.smul_mem
      have hline:K∙Matrix.vecMulVec (t j) (b j)≤F :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨j,rfl⟩)
      exact hline (sandwich_old_dyad T i (t j) (b j) u w hW hU)
  have :=Submodule.finrank_mono hle
  omega

#print axioms alpha_outer_coordinate
#print axioms native_sandwich
#print axioms point_column_mulVec_mem
#print axioms point_row_vecMul_mem
#print axioms sandwich_old_dyad
#print axioms annihilator_two_stations
end M3Twin
