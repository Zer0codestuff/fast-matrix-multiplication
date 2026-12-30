import NativeFourProportional
import PartialFullDoubleBank
import RestrictedTape
import SharpPlane
/-! Literal coefficient-span five capacity, using independently proved
strict f4 and sharp physical plane capacity. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap M3SharpPlane M3PlaneFilter
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

theorem literalFiveCapacity_W
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (G : Finset I)
    (hspan : Module.finrank K (labelSpan (K:=K) T.W G)≤5) :
    G.card≤9 := by
  classical
  by_contra! hbad
  let N := labelSpan (K:=K) T.W G
  let E := normalTests N
  let G' := Finset.univ\G
  have hd := normalTests_finrank N
  rw [hp,hs] at hd
  change Module.finrank K E+Module.finrank K N=3*3 at hd
  change Module.finrank K N≤5 at hspan
  have hE : supported T G' E := by
    intro C hC i hi
    have hg : i∈G := by
      by_contra! h
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    have hN : T.W i∈N := Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩
    exact T.rotate.beta_zero_of_normal N C hC i hN
  have hGc : G'.card=Fintype.card I-G.card := by
    simp [G',Finset.card_sdiff]
  have hdim := native_f_ge_four h hp hq hs G' E hE (by omega)
  have he4 : Module.finrank K E=4 := by omega
  have h11 : G'.card=11 := by omega
  have hcmax := Submodule.finrank_le (colAggregate E)
  rw [Module.finrank_fintype_fun_eq_card,hp] at hcmax
  have hrmax := Submodule.finrank_le (rowAggregate E)
  rw [Module.finrank_fintype_fun_eq_card,hs] at hrmax
  have hcmin : 2≤Module.finrank K (colAggregate E) := by
    have hh := Submodule.finrank_mono (show E≤columnBank (Q:=S) (colAggregate E) from
      fun C hC=>(test_le_doubleBank E hC).1)
    rw [columnBank_finrank,hs,he4] at hh
    omega
  have hrmin : 2≤Module.finrank K (rowAggregate E) := by
    have hh := Submodule.finrank_mono (test_le_rowOnlyBank E)
    rw [rowOnlyBank_finrank,hp,he4] at hh
    omega
  have hc2 : Module.finrank K (colAggregate E)=2 := by
    by_contra he
    have h12 := native_four_strict_colaggregate h hp hq hs G' E hE he4 (by omega)
    omega
  have hr2 : Module.finrank K (rowAggregate E)=2 := by
    by_contra he
    let E' := E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap
    have hE' := supported_transpose E G' hE
    have hd' := (Submodule.equivMapOfInjective _
      (Matrix.transposeLinearEquiv P S K K).injective E).finrank_eq
    change Module.finrank K E=Module.finrank K E' at hd'
    have h4' : Module.finrank K E'=4 := hd'.symm.trans he4
    have hc' : Module.finrank K (colAggregate E')=3 := by
      change Module.finrank K (rowAggregate E)=3
      omega
    have h12 := native_four_strict_colaggregate h.reverse.rotate hs hq hp G' E' hE' h4' hc'
    omega
  let H := colAggregate E
  let R := rowAggregate E
  have hD := doubleBank_finrank_two_left H R hc2
  rw [hr2] at hD
  have hEq : E=doubleBank H R := Submodule.eq_of_le_of_finrank_le
    (test_le_doubleBank E) (by omega)
  have hBudget := full_doubleBank_projected_U_budget hq G' H R hc2 hr2
    (nativeThirdExact_of_exact h _) (hEq ▸ hE)
  have hle := columnBank_le_activeU h G' E hE
  have hcB : Module.finrank K (columnBank (Q:=Q) H)=6 := by
    rw [columnBank_finrank,hq,hc2]
  have heq : columnBank (Q:=Q) H=activeU T G' :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hPlane : planeGroup T H G' := by
    intro i hi q
    have hm : T.U i∈columnBank (Q:=Q) H := heq.symm ▸ activeU_mem T G' i hi
    exact hm q
  have h8 := sharp_plane8 h hp hq hs hr H hc2 G' hPlane
  omega

#print axioms literalFiveCapacity_W
end M3Native
