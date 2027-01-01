import ProjectedPhysicalBudget
import ConductorGeometry

/-! Exact projected response columns have dimension at most two
for an independent physical E5. Evaluating them at any nonzero
rank-one normal has full projected output, by the zero-product
support lemma. The construction is valid after scalar extension. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def probeLin (probe:Fin 2→Fin 3→F) : (Fin 3→F)→ₗ[F](Fin 2→F) :=
  (Matrix.of probe).mulVecLin

theorem independent_probe_surjective (probe:Fin 2→Fin 3→F)
    (h:LinearIndependent F probe) : Function.Surjective (probeLin probe) := by
  let M:Matrix (Fin 2) (Fin 3) F:=Matrix.of probe
  have hr:M.rank=2:=by
    rw [←Matrix.finrank_span_range_row]
    change Module.finrank F (Submodule.span F (Set.range probe))=2
    rw [finrank_span_eq_card h,Fintype.card_fin]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank F M.mulVecLin.range=Module.finrank F (Fin 2→F)
  rw [Matrix.finrank_range_mulVecLin,hr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

def responseColumn {d:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (i:I):Fin d×Fin 2→F :=
  physicalProbeMap N B probe (T.physicalQ eta i)

theorem moving_response_column_cap
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (E:Submodule F (MatThree F)) (hE:E≤T.physicalE eta) (he:Module.finrank F E=5)
    (N:Submodule F (MatThree F)) (hN:∀ X∈N,∀ C∈E,tracePairLin C X=0)
    {d:Nat} (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (hProbe:∀ j,dotProduct (probe j) eta=0) :
    Module.finrank F (Submodule.span F (Set.range (responseColumn T eta N B probe)))≤2 := by
  let M:Matrix (Fin d×Fin 2) I F:=Matrix.of fun p i=>responseColumn T eta N B probe i p
  have hb:=projected_physical_budget T h eta heta E hE N hN B probe hProbe
  change M.rank+9+2*Module.finrank F E≤Fintype.card I at hb
  change Module.finrank F (Submodule.span F (Set.range M.col))≤2
  rw [Matrix.finrank_span_range_col]
  omega

def responseAtNormal {d:Nat} (N:Submodule F (MatThree F))
    (B:Basis (Fin d) F N) (X:N) : (Fin d×Fin 2→F)→ₗ[F](Fin 2→F) where
  toFun w j:=∑ k:Fin d,B.repr X k*w (k,j)
  map_add' w v:=by funext j;simp [mul_add,Finset.sum_add_distrib]
  map_smul' c w:=by
    funext j
    simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem responseAtNormal_apply {d:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (X:N) (i:I) :
    responseAtNormal N B X (responseColumn T eta N B probe i)=
      probeLin probe (T.physicalQ eta i X.val) := by
  have hsum:∑ k:Fin d,B.repr X k • (B k).val=X.val:=by
    have hh:=congrArg (fun y:N=>y.val) (B.sum_repr X)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
  funext j
  change (∑ k:Fin d,B.repr X k*dotProduct (probe j) (T.physicalQ eta i (B k).val))=
    dotProduct (probe j) (T.physicalQ eta i X.val)
  rw [←hsum,map_sum,dotProduct_sum]
  simp [map_smul,dotProduct_smul,smul_eq_mul]

theorem rankone_responseAtNormal_full {d:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (hProbe:LinearIndependent F probe)
    (hgen:∀ u:Fin 3→F,u≠0→∀ C:MatThree F,(∀ i,T.maskLin eta u i*T.beta C i=0)→C=0)
    (X:N) (u s:Fin 3→F) (hu:u≠0) (hs:s≠0) (hX:X.val=Matrix.vecMulVec s u) :
    (Submodule.span F (Set.range (responseColumn T eta N B probe))).map (responseAtNormal N B X)=⊤ := by
  rw [Submodule.map_span,←Set.range_comp]
  have hh:responseAtNormal N B X ∘ responseColumn T eta N B probe=
    probeLin probe ∘ (fun i=>T.maskLin eta u i • (T.V i).mulVec s):=by
    funext i
    rw [Function.comp_apply,responseAtNormal_apply,Function.comp_apply]
    congr 1
    change (T.V i*X.val*T.U i).mulVec eta=T.maskLin eta u i • (T.V i).mulVec s
    rw [hX,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,
        Matrix.mulVec_smul,T.maskLin_dot,op_smul_eq_smul]
  rw [hh,Set.range_comp,←Submodule.map_span]
  rw [generic_rankone_response_span_top eta u hu s hs hgen,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (independent_probe_surjective probe hProbe)

set_option pp.fullNames true
#print axioms independent_probe_surjective
#print axioms moving_response_column_cap
#print axioms responseAtNormal_apply
#print axioms rankone_responseAtNormal_full
end M3Integration
