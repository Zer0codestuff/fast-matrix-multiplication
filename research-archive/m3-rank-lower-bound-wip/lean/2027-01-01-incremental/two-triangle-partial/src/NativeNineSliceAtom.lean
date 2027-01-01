import RankOneSupportSix
import TwoTriangleBankSeven
import CNoConicProof07

/-! Native full-aggregate test family on at most nine labels:
the two literal held banks must both be actual bases. Consequently
every rank-one test in the family has exactly three active labels.
No semisimple or generic-diagonal classification is needed. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

 theorem span_basis_from_card {X:Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (v:I→X) (G:Finset I) (h:G.card≤Module.finrank K (labelSpan (K:=K) v G)):
    LinearIndependent K (fun i:{i//i∈G}=>v i.val):=by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {i // i∈G} ≤ Module.finrank K (labelSpan (K:=K) v G)
  rwa [Fintype.card_coe]

theorem span_basis_subset {X:Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (v:I→X) (G H:Finset I) (hHG:H⊆G)
    (hli:LinearIndependent K (fun i:{i//i∈G}=>v i.val)):
    Module.finrank K (labelSpan (K:=K) v H)=H.card:=by
  let f : {i//i∈H}→{i//i∈G}:=fun i=>⟨i.val,hHG i.property⟩
  have hf:Function.Injective f:=by intro i j hh;apply Subtype.ext;exact congrArg (fun z:{i//i∈G}=>z.val) hh
  have hl:LinearIndependent K (fun i:{i//i∈H}=>v i.val):=hli.comp f hf
  have he:=finrank_span_eq_card hl
  change Module.finrank K (labelSpan (K:=K) v H)=Fintype.card {i//i∈H} at he
  rwa [Fintype.card_coe] at he

theorem full_native_nine_rankOne_atom {T:TTape} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Mat3 K)) (hE:supported T G E)
    (hcard:G.card≤9) (hU:Module.finrank K (colAggregate E)=3) (hV:Module.finrank K (rowAggregate E)=3)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0) (hC:dyad a r∈E):
    CAtom T (activeSlice T (dyad a r)):=by
  classical
  have hu:=col_mass_to_U h G E hE
  have hv:=row_mass_to_V h G E hE
  rw [Fintype.card_fin,hU] at hu
  rw [Fintype.card_fin,hV] at hv
  have hiu:=span_basis_from_card T.U G (by change G.card≤Module.finrank K (activeU T G);omega)
  have hiv:=span_basis_from_card T.V G (by change G.card≤Module.finrank K (activeV T G);omega)
  let H:=activeSlice T (dyad a r)
  have hHG:H⊆G:=by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hE _ hC i hn)
  have hrU:=span_basis_subset T.U G H hHG hiu
  have hrV:=span_basis_subset T.V G H hHG hiv
  change Module.finrank K (activeU T H)=H.card at hrU
  change Module.finrank K (activeV T H)=H.card at hrV
  have hh:=native_slice_sylvester h (dyad a r)
  change Module.finrank K (activeU T H)+Module.finrank K (activeV T H)≤H.card+3*Module.finrank K (dyad a r).mulVecLin.range at hh
  rw [hrU,hrV] at hh
  have he:Module.finrank K (dyad a r).mulVecLin.range=1:=by
    change Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range=1
    rw [outer_range_eq_point a r hr,finrank_span_singleton ha]
  rw [he] at hh
  have hmin:=rankOne_support_mass_U h a r ha hr
  rw [Fintype.card_fin] at hmin
  change 3≤Module.finrank K (activeU T H) at hmin
  rw [hrU] at hmin
  have h3:H.card=3:=by omega
  exact ⟨h3,a,r,ha,hr,rfl⟩

#print axioms span_basis_from_card
#print axioms span_basis_subset
#print axioms full_native_nine_rankOne_atom
end M3TwoTriangle
