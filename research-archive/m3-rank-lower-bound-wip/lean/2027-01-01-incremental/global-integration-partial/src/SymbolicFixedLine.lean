import SymbolicNativeTape
import BinaryQuarticRelation
import NativeFourSupport

/-! A rational generic source cannot lie in a constant proper
physical plane. A nonzero rational row annihilating the source
and one nonzero constant vector annihilates no other independent
constant vector. This identifies the inactive literal columnbank
without invoking a rational-map degree or separability theorem. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor MvPolynomial M3Native Module
variable {K:Type*} [Field K]

def sourceConstVec (x:Fin 3→K):Fin 3→SourceField K:=fun j=>sourceEmbedding K (x j)

@[simp] theorem sourceConstVec_zero : sourceConstVec (0:Fin 3→K)=0 := by
  funext j
  exact map_zero _

theorem source_constant_vec_injective : Function.Injective (sourceConstVec (K:=K)) := by
  intro x y he
  funext j
  exact (sourceEmbedding K).injective (congrFun he j)

theorem symbolicSource_dot_fixed_nonzero (p:Fin 3→K) (hp:p≠0) :
    dotProduct (sourceConstVec p) (symbolicSource K)≠0 := by
  intro hz
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  let q:R:=∑ j:Fin 3,MvPolynomial.C (p j)*MvPolynomial.X j
  have hq:algebraMap R F q=0:=by
    simp only [q,map_sum,map_mul]
    exact hz
  have hq0:q=0:=IsFractionRing.injective R F (by simpa using hq)
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hp
  have hh:=congrArg (MvPolynomial.eval (Pi.single j (1:K))) hq0
  simp [q,map_sum,map_mul,Pi.single_apply,Finset.sum_ite_eq'] at hh
  exact hj hh

theorem symbolicSource_ne_zero (K:Type*) [Field K] : symbolicSource K≠0 := by
  intro h
  have hp:(Pi.single (0:Fin 3) (1:K):Fin 3→K)≠0:=by
    intro he
    have hh:=congrFun he 0
    simp at hh
  exact symbolicSource_dot_fixed_nonzero (Pi.single (0:Fin 3) 1) hp (by rw [h,dotProduct_zero])

theorem sourceConstVec_cross (x y:Fin 3→K) :
    rowCross3 (sourceConstVec x) (sourceConstVec y)=sourceConstVec (rowCross3 x y) := by
  funext j
  fin_cases j <;> simp [rowCross3,sourceConstVec,map_mul,map_sub]

theorem fixed_annihilator_ray
    (eta0:Fin 3→K) (hk:eta0≠0) (f:Fin 3→SourceField K) (hf:f≠0)
    (hfe:dotProduct f (symbolicSource K)=0) (hfk:dotProduct f (sourceConstVec eta0)=0)
    (x:Fin 3→K) (hfx:dotProduct f (sourceConstVec x)=0) :
    x∈K∙eta0 := by
  by_contra hn
  have hcross:rowCross3 eta0 x≠0:=fun he=>hn (rowCross3_zero_proportional eta0 x hk he)
  have hc':rowCross3 (sourceConstVec eta0) (sourceConstVec x)≠0:=by
    rw [sourceConstVec_cross]
    intro he
    exact hcross (source_constant_vec_injective (he.trans sourceConstVec_zero.symm))
  have hk':sourceConstVec eta0≠0:=fun he=>hk (source_constant_vec_injective (he.trans sourceConstVec_zero.symm))
  have hLI:LinearIndependent (SourceField K)
      (![sourceConstVec eta0,sourceConstVec x]:Fin 2→Fin 3→SourceField K):=
    (LinearIndependent.pair_iff' hk').mpr (fun c hc=>by
      apply hc'
      rw [←hc]
      funext j
      fin_cases j <;> simp [rowCross3,Pi.smul_apply,smul_eq_mul] <;> ring)
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp
    (orthogonal_to_independent_pair_is_cross_line (sourceConstVec eta0) (sourceConstVec x) f
      hLI (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]))
  have ha0:a≠0:=fun hz=>hf (by rw [←ha,hz,zero_smul])
  rw [←ha,sourceConstVec_cross,smul_dotProduct] at hfe
  exact symbolicSource_dot_fixed_nonzero (rowCross3 eta0 x) hcross ((smul_eq_zero.mp hfe).resolve_left ha0)

theorem symbolic_constant_not_source_span (k:Fin 3→K) (hk:k≠0) :
    sourceConstVec k∉(SourceField K)∙symbolicSource K := by
  let H:Submodule K (Fin 3→K):=(dotLin k).ker
  have hH:Module.finrank K H=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin k) (fun hz=>hk (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  obtain ⟨r,hr,hr0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (show H≠⊥ by intro he;rw [he,finrank_bot] at hH;omega)
  have he:dotProduct (sourceConstVec r) (sourceConstVec k)=0:=by
    have hh:=LinearMap.mem_ker.mp hr
    change dotProduct k r=0 at hh
    rw [dotProduct_comm] at hh
    have hhmap:=congrArg (sourceEmbedding K) hh
    simpa [dotProduct,map_sum,map_mul,sourceConstVec] using hhmap
  intro h
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp h
  have ha0:a≠0:=fun hz=>hk (source_constant_vec_injective (by rw [←ha,hz,zero_smul,sourceConstVec_zero]))
  rw [←ha,dotProduct_smul] at he
  exact symbolicSource_dot_fixed_nonzero r hr0 ((smul_eq_zero.mp he).resolve_left ha0)

set_option pp.fullNames true
#print axioms symbolicSource_dot_fixed_nonzero
#print axioms symbolicSource_ne_zero
#print axioms fixed_annihilator_ray
#print axioms symbolic_constant_not_source_span
end M3Integration
