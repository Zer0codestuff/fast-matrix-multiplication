import CNoConicProof03
import CNoConicProof02
import CNoConicProof01
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import CapacityIntegration
import TwoDimBank
import StationaryFibre
import FibreSections

/- BEGIN ORIGINAL FixedSmoothConic -/

/-! A ternary quadratic form vanishing on a two-dimensional physical
linear plane is reducible; its discriminant is zero. Consequently a
fixed nondegenerate conic can contain the image of a literal map only
when that map has rank at most one, impossible for an exact 21-tape. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem quad_sub_coeffs (c d:Fin 6→K) (x:Fin 3→K) :
    quad (c-d) x=quad c x-quad d x := by
  simp [quad]
  ring

theorem quad_plane_factor (c:Fin 6→K) (f z:Fin 3→K)
    (hz:dotProduct f z=1)
    (hplane:∀ x:Fin 3→K,dotProduct f x=0→quad c x=0) :
    ∀ x:Fin 3→K,quad c x=dotProduct f x*dotProduct ((polarMatrix c).mulVec z-(quad c z) • f) x := by
  intro x
  let a := dotProduct f x
  let y := x-a • z
  have hy : dotProduct f y=0 := by
    change dotProduct f (x-a • z)=0
    rw [dotProduct_sub,dotProduct_smul,hz,smul_eq_mul,mul_one,sub_self]
  have hyq := hplane y hy
  have he : a • z+y=x := by
    dsimp [y]
    abel
  have hp := polar_pair c (a • z) y
  rw [he,quad_smul,hyq,sub_zero,Matrix.mulVec_smul,smul_dotProduct] at hp
  have hpy : dotProduct ((polarMatrix c).mulVec z) y=
      dotProduct ((polarMatrix c).mulVec z) x-a*(2*quad c z) := by
    dsimp [y]
    rw [dotProduct_sub,dotProduct_smul,polar_self,smul_eq_mul]
  rw [hpy,smul_eq_mul] at hp
  change quad c x=a*dotProduct ((polarMatrix c).mulVec z-quad c z • f) x
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  change quad c x=a*(dotProduct ((polarMatrix c).mulVec z) x-quad c z*a)
  linear_combination -hp

theorem quad_plane_discriminant_zero (c:Fin 6→K) (f z:Fin 3→K)
    (hz:dotProduct f z=1)
    (hplane:∀ x:Fin 3→K,dotProduct f x=0→quad c x=0) :
    discriminant c=0 := by
  let g := (polarMatrix c).mulVec z-quad c z • f
  have he : c=productCoefficients f g := by
    apply sub_eq_zero.mp
    apply quad_coeff_zero
    intro x
    rw [quad_sub_coeffs,quad_productCoefficients,quad_plane_factor c f z hz hplane]
    simp [g]
  rw [he,discriminant_productCoefficients]

theorem fixed_nondegenerate_map_rank_one
    (c:Fin 6→K) (hc:discriminant c≠0)
    (M:Matrix (Fin 3) (Fin 3) K) (hM:∀ x,quad c (M.mulVec x)=0) :
    Module.finrank K M.mulVecLin.range≤1 := by
  classical
  by_contra! hbig
  let H := M.mulVecLin.range
  have hh : ∀ x∈H,quad c x=0 := by
    rintro x ⟨y,rfl⟩
    exact hM y
  have hmax := Submodule.finrank_le H
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
  by_cases h3:Module.finrank K H=3
  · have he:H=⊤ := by apply Submodule.eq_top_of_finrank_eq; rw [h3,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    have hzero := quad_coeff_zero c (fun x=>hh x (by rw [he]; exact Submodule.mem_top))
    exact hc (by rw [hzero]; simp [discriminant])
  have h2:Module.finrank K H=2 := by change 1<Module.finrank K H at hbig; omega
  have hlt : H<⊤ := lt_of_le_of_ne le_top (fun he=>by
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h2
    omega)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨l,hl,hHl⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨f,hf⟩ := dotLin_surjective l
  have hf0:f≠0 := by
    intro hz
    exact hl (by rw [← hf,hz]; simp [dotLin])
  have hedim := nonzeroForm_ker_finrank (dotLin f)
    (fun hz=>hf0 (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hedim
  have he : H=(dotLin f).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [hf]
      exact hHl
    · omega
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hf0
  let z:Fin 3→K:=Pi.single j ((f j)⁻¹)
  have hz:dotProduct f z=1 := by simp [z,dotProduct,Pi.single_apply,hj]
  apply hc
  exact quad_plane_discriminant_zero c f z hz (fun x hx=>hh x (by rw [he]; exact LinearMap.mem_ker.mpr hx))

theorem fixed_nondegenerate_conic_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (c:Fin 6→K) (hc:discriminant c≠0) :
    ¬∀ i x,quad c ((T.U i).mulVec x)=0 := by
  intro hconic
  obtain ⟨i,hi⟩ := not_all_U_rank_one h hI
  have hh := fixed_nondegenerate_map_rank_one c hc (T.U i) (hconic i)
  omega

#print axioms quad_plane_factor
#print axioms quad_plane_discriminant_zero
#print axioms fixed_nondegenerate_map_rank_one
#print axioms fixed_nondegenerate_conic_impossible
end M3NoConic
/- END ORIGINAL FixedSmoothConic -/
/- BEGIN ORIGINAL PolynomialConic -/

/-! Polynomial Veronese evaluation of the literal U bank. A singular
specialization on linearly independent source coordinates contradicts
the 21-label tape immediately, because each linear component contains
at most nine labels. Thus no generic reducible-conic uniqueness
argument is necessary. -/
open scoped BigOperators Matrix
namespace M3NoConic
open MvPolynomial M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

section Algebra
variable {R:Type*} [CommRing R]
def veronese (v:Fin 3→R) (j:Fin 6) : R :=
  match j.val with
  | 0 => v 0^2
  | 1 => v 1^2
  | 2 => v 2^2
  | 3 => v 0*v 1
  | 4 => v 0*v 2
  | _ => v 1*v 2

theorem map_veronese {S:Type*} [CommRing S] (ψ:R→+* S)
    (v:Fin 3→R) (j:Fin 6) :
    ψ (veronese v j)=veronese (fun k=>ψ (v k)) j := by
  have hc:∀ j:Fin 6,j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by decide
  rcases hc j with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [veronese]

theorem quad_eq_veronese_sum (c:Fin 6→R) (v:Fin 3→R) :
    quad c v=∑ j,veronese v j*c j := by
  simp [quad,veronese,Fin.sum_univ_succ]
  ring

theorem map_quad {S:Type*} [CommRing S] (ψ:R→+* S) (c:Fin 6→R) (v:Fin 3→R) :
    ψ (quad c v)=quad (fun i=>ψ (c i)) (fun i=>ψ (v i)) := by
  simp [quad]

theorem map_discriminant {S:Type*} [CommRing S] (ψ:R→+* S) (c:Fin 6→R) :
    ψ (discriminant c)=discriminant (fun i=>ψ (c i)) := by
  simp [discriminant, map_ofNat]
end Algebra

noncomputable def sourceEval (M:Matrix (Fin 3) (Fin 3) K) : Fin 3→SourceRing K :=
  fun p=>sourceLinear (M p)

noncomputable def conicColumns (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    I→Fin 6→SourceRing K := fun i=>veronese (sourceEval (T.U i))

theorem sourceEval_homogeneous (M:Matrix (Fin 3) (Fin 3) K) (j:Fin 3) :
    (sourceEval M j).IsHomogeneous 1 := sourceLinear_homogeneous _

theorem veronese_homogeneous (v:Fin 3→SourceRing K)
    (hv:∀ j,(v j).IsHomogeneous 1) (j:Fin 6) :
    (veronese v j).IsHomogeneous 2 := by
  have hcase:∀ j:Fin 6,j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by decide
  rcases hcase j with rfl|rfl|rfl|rfl|rfl|rfl
  · change (v 0^2).IsHomogeneous 2
    rw [pow_two]
    exact (hv 0).mul (hv 0)
  · change (v 1^2).IsHomogeneous 2
    rw [pow_two]
    exact (hv 1).mul (hv 1)
  · change (v 2^2).IsHomogeneous 2
    rw [pow_two]
    exact (hv 2).mul (hv 2)
  · change (v 0*v 1).IsHomogeneous 2
    exact (hv 0).mul (hv 1)
  · change (v 0*v 2).IsHomogeneous 2
    exact (hv 0).mul (hv 2)
  · change (v 1*v 2).IsHomogeneous 2
    exact (hv 1).mul (hv 2)

theorem conicColumns_homogeneous (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    ∀ i j,(conicColumns T i j).IsHomogeneous 2 := by
  intro i j
  exact veronese_homogeneous _ (sourceEval_homogeneous _) j

theorem conic_relation_quad
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (q:Fin 6→SourceRing K)
    (hq:relationVector (conicColumns T) q) :
    ∀ i,quad q (sourceEval (T.U i))=0 := by
  intro i
  rw [quad_eq_veronese_sum]
  exact hq.2 i

theorem map_source_normalEvaluation {L:Type*} [Field L] [Algebra K L]
    (ψ:SourceRing K→+* L) (hC:∀ a,ψ (C a)=algebraMap K L a)
    (f:Fin 3→L) (M:Matrix (Fin 3) (Fin 3) K) :
    dotProduct f (fun p=>ψ (sourceEval M p))=
      normalEvaluation (K:=K) (fun j=>ψ (X j)) f M := by
  simp only [dotProduct,sourceEval,sourceLinear,map_sum,map_mul,hC,Finset.mul_sum]
  change _=∑ p,∑ j,algebraMap K L (M p j)*(f p*ψ (X j))
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem no_singular_specialization_independent_source {L:Type*} [Field L]
    [IsAlgClosed L] [Algebra K L]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (q:Fin 6→SourceRing K) (hq:relationVector (conicColumns T) q)
    (ψ:SourceRing K→+* L) (hC:∀ a,ψ (C a)=algebraMap K L a)
    (heta:LinearIndependent K (fun j:Fin 3=>ψ (X j)))
    (hq0:(fun j=>ψ (q j))≠0) : ψ (discriminant q)≠0 := by
  classical
  intro hd
  have hd' : discriminant (fun j=>ψ (q j))=0 := by rwa [map_discriminant] at hd
  obtain ⟨f,g,hf,hg,hfac⟩ := zero_discriminant_factor (fun j=>ψ (q j)) hq0 hd'
  let eta : Fin 3→L := fun j=>ψ (X j)
  let G := Finset.univ.filter fun i=>normalEvaluation (K:=K) eta f (T.U i)=0
  let H := Finset.univ.filter fun i=>normalEvaluation (K:=K) eta g (T.U i)=0
  have hcover : G∪H=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    have hh := congrArg ψ (conic_relation_quad T q hq i)
    rw [map_quad,map_zero,hfac,map_source_normalEvaluation ψ hC f,
      map_source_normalEvaluation ψ hC g] at hh
    rcases mul_eq_zero.mp hh with hfi|hgi
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩)
  have hG := nonlinear_component_card_le_nine h (by omega) eta f heta hf G
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  have hH := nonlinear_component_card_le_nine h (by omega) eta g heta hg H
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  have hc := Finset.card_union_le (s:=G) (t:=H)
  rw [hcover,Finset.card_univ,hI] at hc
  omega

theorem generic_source_injective_specialization_nondegenerate
    {L:Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (q:Fin 6→SourceRing K) (hq:relationVector (conicColumns T) q)
    (ψ:SourceRing K→+* L) (hψ:Function.Injective ψ)
    (hC:∀ a,ψ (C a)=algebraMap K L a) :
    discriminant q≠0 := by
  have hli : LinearIndependent K (fun j:Fin 3=>ψ (X j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    by_contra hn
    have he:ψ (sourceLinear c)=0 := by simpa [sourceLinear,map_sum,map_mul,hC,← Algebra.smul_def] using hc
    exact sourceLinear_nonzero c (fun he=>hn (by intro i; exact congrFun he i)) (hψ (by simpa using he))
  have hq0:(fun j=>ψ (q j))≠0 := by
    intro he
    apply hq.1
    funext j
    exact hψ (by simpa using congrFun he j)
  intro hd
  exact no_singular_specialization_independent_source h hI q hq ψ hC hli hq0 (by rw [hd,map_zero])

#print axioms map_veronese
#print axioms quad_eq_veronese_sum
#print axioms veronese_homogeneous
#print axioms conicColumns_homogeneous
#print axioms conic_relation_quad
#print axioms map_source_normalEvaluation
#print axioms no_singular_specialization_independent_source
#print axioms generic_source_injective_specialization_nondegenerate
end M3NoConic
/- END ORIGINAL PolynomialConic -/
/- BEGIN ORIGINAL ConicDegeneration -/

/-! Any nonzero polynomial conic relation has positive homogeneous
degree and nonzero discriminant. A prime divisor of that discriminant
specializes to a nonzero singular conic. Every such divisor has total
degree one: degree≥2 would keep the three source coordinates
linearly independent and is excluded by the nonlinear component cap. -/
open scoped BigOperators Matrix
namespace M3NoConic
open MvPolynomial M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem relation_discriminant_ne_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (q:Fin 6→SourceRing K) (hq:relationVector (conicColumns T) q) :
    discriminant q≠0 := by
  let R := SourceRing K
  let F := FractionRing R
  let L := AlgebraicClosure F
  let ψ : R→+* L := (algebraMap F L).comp (algebraMap R F)
  letI : Algebra K L := (ψ.comp MvPolynomial.C).toAlgebra
  exact generic_source_injective_specialization_nondegenerate h hI q hq ψ
    ((algebraMap F L).injective.comp (IsFractionRing.injective R F)) (fun a=>rfl)

theorem eval_sourceEval
    (M:Matrix (Fin 3) (Fin 3) K) (eta:Fin 3→K) (p:Fin 3) :
    eval eta (sourceEval M p)=M.mulVec eta p := by
  simp [sourceEval,sourceLinear,Matrix.mulVec,dotProduct]

theorem homogeneous_relation_degree_positive
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (q:Fin 6→SourceRing K) (n:ℕ) (hq:relationVector (conicColumns T) q)
    (hhom:∀ j,(q j).IsHomogeneous n) : 0<n := by
  by_contra! hzero
  have hn:n=0 := by omega
  let c : Fin 6→K := fun j=>(q j).coeff 0
  have hqC (j:Fin 6) : q j=C (c j) := by
    apply totalDegree_eq_zero_iff_eq_C.mp
    have hh := (hhom j).totalDegree_le
    omega
  have hdisc : discriminant c≠0 := by
    intro hz
    apply relation_discriminant_ne_zero h hI q hq
    have hh : discriminant q=C (discriminant c) := by
      have he:q=fun j=>C (c j) := funext hqC
      rw [he]
      exact (map_discriminant (C:K→+* SourceRing K) c).symm
    rw [hh,hz,map_zero]
  have hfixed : ∀ i eta,quad c ((T.U i).mulVec eta)=0 := by
    intro i eta
    have hh := congrArg (eval eta) (conic_relation_quad T q hq i)
    rw [map_quad,map_zero] at hh
    simp_rw [hqC,eval_C,eval_sourceEval] at hh
    exact hh
  exact fixed_nondegenerate_conic_impossible h (by omega) c hdisc hfixed

theorem discriminant_homogeneous {q:Fin 6→SourceRing K} {n:ℕ}
    (hhom:∀ j,(q j).IsHomogeneous n) :
    (discriminant q).IsHomogeneous (3*n) := by
  unfold discriminant
  have hone:((1:SourceRing K)).IsHomogeneous 0:=isHomogeneous_one (Fin 3) K
  have hconst:((4:SourceRing K)).IsHomogeneous 0 := by
    convert ((hone.add hone).add hone).add hone using 1 <;> norm_num <;> ring
  have hterm₁:(4*q 0*q 1*q 2).IsHomogeneous (3*n) := by
    have hh := ((hconst.mul (hhom 0)).mul (hhom 1)).mul (hhom 2)
    convert hh using 1 <;> omega
  have hterm₂:(q 3*q 4*q 5).IsHomogeneous (3*n) := by
    convert ((hhom 3).mul (hhom 4)).mul (hhom 5) using 1 <;> omega
  have hterm₃:(q 0*q 5^2).IsHomogeneous (3*n) := by
    convert (hhom 0).mul ((hhom 5).pow 2) using 1 <;> omega
  have hterm₄:(q 1*q 4^2).IsHomogeneous (3*n) := by
    convert (hhom 1).mul ((hhom 4).pow 2) using 1 <;> omega
  have hterm₅:(q 2*q 3^2).IsHomogeneous (3*n) := by
    convert (hhom 2).mul ((hhom 3).pow 2) using 1 <;> omega
  exact ((((hterm₁.add hterm₂).sub hterm₃).sub hterm₄).sub hterm₅)

theorem primitive_discriminant_linear_divisor
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (q:Fin 6→SourceRing K) (n:ℕ) (hq:relationVector (conicColumns T) q)
    (hhom:∀ j,(q j).IsHomogeneous n)
    (hprimitive:∀ d:SourceRing K,d≠0→¬IsUnit d→∃ j,¬d∣q j) :
    ∃ d:SourceRing K,Irreducible d ∧ d∣discriminant q ∧ d.totalDegree=1 := by
  have hn := homogeneous_relation_degree_positive h hI q n hq hhom
  have hdisc := relation_discriminant_ne_zero h hI q hq
  have hdeg := (discriminant_homogeneous hhom).totalDegree hdisc
  have hnonunit:¬IsUnit (discriminant q) := by
    intro he
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp he
    have hr0:r≠0 := by intro hz; rw [hz,mul_zero] at hr; exact zero_ne_one hr
    have hh := totalDegree_mul_of_isDomain hdisc hr0
    rw [hr,totalDegree_one,hdeg] at hh
    omega
  obtain ⟨d,hdirr,hddvd⟩ := WfDvdMonoid.exists_irreducible_factor hnonunit hdisc
  have hdpos : 0<d.totalDegree := by
    by_contra! hzero
    have he:d.totalDegree=0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp he
    have hcn:d.coeff 0≠0 := by intro hz; exact hdirr.ne_zero (by rw [hc,hz,map_zero])
    apply hdirr.not_isUnit
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr hcn).map C
  have hlinear:d.totalDegree=1 := by
    by_contra! hnot
    have hnlin:2≤d.totalDegree := by omega
    obtain ⟨L,hL,hLa,ψ,hψ⟩ := divisor_specialization d hdirr
    letI : Field L := hL
    letI : IsAlgClosed L := hLa
    letI : Algebra K L := (ψ.comp MvPolynomial.C).toAlgebra
    have hC : ∀ a,ψ (C a)=algebraMap K L a := fun a=>rfl
    have hli := nonlinear_divisor_source_independent ψ d hψ hC hnlin
    obtain ⟨j,hj⟩ := hprimitive d hdirr.ne_zero hdirr.not_isUnit
    have hq0:(fun j=>ψ (q j))≠0 := by
      intro he
      apply hj
      apply (hψ (q j)).mp
      exact congrFun he j
    have hdelta : ψ (discriminant q)=0 := (hψ _).mpr hddvd
    exact no_singular_specialization_independent_source h hI q hq ψ hC hli hq0 hdelta
  exact ⟨d,hdirr,hddvd,hlinear⟩

#print axioms relation_discriminant_ne_zero
#print axioms homogeneous_relation_degree_positive
#print axioms discriminant_homogeneous
#print axioms primitive_discriminant_linear_divisor
end M3NoConic
/- END ORIGINAL ConicDegeneration -/
/- BEGIN ORIGINAL RelationOpen -/

/-! Absence of polynomial relations yields a concrete nonzero
polynomial open condition for absence of specialized coefficient
relations. Construct a rational left inverse and clear its finite
denominator bank once; no determinant-minor selector is needed. -/
open scoped BigOperators
namespace M3NoConic
open MvPolynomial M3Foundation M3Conductor M3Native
variable {K σ I J:Type*} [Field K] [Fintype I] [Fintype J] [Finite σ]

theorem clear_fraction_family {R F J:Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype J]
    (x:J→F) :
    ∃ (d:R) (q:J→R),d≠0 ∧ ∀ j,algebraMap R F (q j)=algebraMap R F d*x j := by
  classical
  let d := IsLocalization.commonDenom (nonZeroDivisors R) Finset.univ x
  let q : J→R := fun j=>IsLocalization.integerMultiple (nonZeroDivisors R) Finset.univ x ⟨j,Finset.mem_univ _⟩
  have hd : (d:R)≠0 := by
    intro hz
    have hh := d.property
    rw [hz] at hh
    exact zero_notMem_nonZeroDivisors hh
  refine ⟨d,q,hd,?_⟩
  intro j
  have he := IsLocalization.map_integerMultiple (nonZeroDivisors R) Finset.univ x ⟨j,Finset.mem_univ _⟩
  change algebraMap R F (q j)=(d:R) • x j at he
  rw [Algebra.smul_def] at he
  exact he

theorem absent_poly_relation_open
    (M:I→J→MvPolynomial σ K) (hn:¬∃ q,relationVector M q) :
    ∃ p:MvPolynomial σ K,p≠0 ∧
      ∀ eta:σ→K,eval eta p≠0→∀ c:J→K,(∀ i,∑ j,eval eta (M i j)*c j=0)→c=0 := by
  classical
  let R := MvPolynomial σ K
  let F := FractionRing R
  let C₀ : J→I→F := fun j i=>algebraMap R F (M i j)
  have hli : LinearIndependent F C₀ := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx
    by_contra hxn
    obtain ⟨d,q,hd,hq⟩ := clear_fraction_family (R:=R) (F:=F) x
    have hdn:algebraMap R F d≠0 :=
      fun hz=>hd (IsFractionRing.injective R F (by simpa using hz))
    have hq0:q≠0 := by
      intro hz
      apply hxn
      intro j
      have hh := hq j
      rw [show q j=0 from congrFun hz j,map_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hdn
    apply hn
    refine ⟨q,hq0,?_⟩
    intro i
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,map_zero,hq]
    have hh := congrFun hx i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,C₀,Pi.zero_apply] at hh
    rw [← mul_zero (algebraMap R F d),← hh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hdual (k:J) : ∃ w:I→F,∀ j,dotProduct w (C₀ j)=if j=k then 1 else 0 := by
    obtain ⟨l,hl⟩ := linear_interpolate hli (fun j:J=>if j=k then (1:F) else 0)
    obtain ⟨w,hw⟩ := dotLin_surjective l
    exact ⟨w,fun j=>(LinearMap.congr_fun hw (C₀ j)).trans (hl j)⟩
  choose w hw using hdual
  obtain ⟨d,q,hd,hq⟩ := clear_fraction_family (R:=R) (F:=F) (fun u:J×I=>w u.1 u.2)
  have hpoly (k j:J) : ∑ i,q (k,i)*M i j=if j=k then d else 0 := by
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,hq]
    have hh := hw k j
    simp only [dotProduct,C₀] at hh
    calc
      _ = algebraMap R F d*(∑ i,w k i*algebraMap R F (M i j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hh]; split_ifs <;> simp
  refine ⟨d,hd,?_⟩
  intro eta hη c hc
  funext k
  have he (j:J) : ∑ i,eval eta (q (k,i))*eval eta (M i j)=if j=k then eval eta d else 0 := by
    have hh := congrArg (eval eta) (hpoly k j)
    simpa [map_sum,map_mul,apply_ite] using hh
  have hsum : (∑ j,(if j=k then eval eta d else 0)*c j)=0 := by
    simp_rw [← he,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i,eval eta (q (k,i))*(∑ j,eval eta (M i j)*c j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := by simp [hc]
  simp [ite_mul] at hsum
  exact hsum.resolve_left hη

#print axioms clear_fraction_family
#print axioms absent_poly_relation_open
end M3NoConic
/- END ORIGINAL RelationOpen -/
/- BEGIN ORIGINAL ConicLineReduction -/

/-! Exact algebraic reduction of generic no-conic to the physically
restricted source-line case. The latter is an explicit theorem
premise here, not an asserted axiom. Once it is discharged, clearing
a rational left inverse gives a polynomial open suitable for all
normalized generic conductor constructions. -/
open scoped BigOperators Matrix
namespace M3NoConic
open MvPolynomial M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
universe u v
variable {K:Type u} {I:Type v} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def NoTwoNormalCoverOnLine
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) : Prop :=
  ∀ (L:Type u) [Field L] [IsAlgClosed L] [Algebra K L]
    (eta f g:Fin 3→L),
      Module.finrank K (Submodule.span K (Set.range eta))=2→f≠0→g≠0→
      (∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0)→False

theorem no_polynomial_conic_relation_of_line_exclusion
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (hline:NoTwoNormalCoverOnLine T) :
    ¬∃ q,relationVector (conicColumns T) q := by
  intro hrel
  obtain ⟨n,q,hq,hhom,hprimitive⟩:=primitive_homogeneous_relation _ 2 (conicColumns_homogeneous T) hrel
  obtain ⟨d,hdirr,hddvd,hd1⟩:=primitive_discriminant_linear_divisor h hI q n hq hhom hprimitive
  obtain ⟨L,hL,hLa,ψ,hψ⟩:=divisor_specialization d hdirr
  letI : Field L:=hL
  letI : IsAlgClosed L:=hLa
  letI : Algebra K L:=(ψ.comp MvPolynomial.C).toAlgebra
  have hC:∀ k,ψ (C k)=algebraMap K L k:=fun k=>rfl
  obtain ⟨j,hj⟩:=hprimitive d hdirr.ne_zero hdirr.not_isUnit
  have hq0:(fun j=>ψ (q j))≠0 := by
    intro he
    exact hj ((hψ _).mp (congrFun he j))
  have hd:ψ (discriminant q)=0:=(hψ _).mpr hddvd
  have hnot:¬LinearIndependent K (fun j:Fin 3=>ψ (X j)) :=
    fun hli=>no_singular_specialization_independent_source h hI q hq ψ hC hli hq0 hd
  let eta:Fin 3→L:=fun j=>ψ (X j)
  have heta:Module.finrank K (Submodule.span K (Set.range eta))=2 :=
    linear_source_rank_two ψ d hdirr.ne_zero hd1 hψ hC hnot
  have hdq:discriminant (fun j=>ψ (q j))=0 := by rwa [map_discriminant] at hd
  obtain ⟨f,g,hf,hg,hfac⟩:=zero_discriminant_factor (fun j=>ψ (q j)) hq0 hdq
  have hcover:∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0 := by
    intro i
    have hh:=congrArg ψ (conic_relation_quad T q hq i)
    rw [map_quad,map_zero,hfac,map_source_normalEvaluation ψ hC f,map_source_normalEvaluation ψ hC g] at hh
    exact hh
  exact hline L eta f g heta hf hg hcover

theorem generic_no_quadric_open_of_line_exclusion
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (hline:NoTwoNormalCoverOnLine T) :
    ∃ p:SourceRing K,p≠0 ∧
      ∀ eta:Fin 3→K,eval eta p≠0→
        ∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0 := by
  have hn:=no_polynomial_conic_relation_of_line_exclusion h hI hline
  obtain ⟨p,hp,hopen⟩:=absent_poly_relation_open (conicColumns T) hn
  refine ⟨p,hp,?_⟩
  intro eta hη c hc
  apply hopen eta hη c
  intro i
  have hh:=hc i
  rw [quad_eq_veronese_sum] at hh
  have he:∀ j,eval eta (conicColumns T i j)=veronese ((T.U i).mulVec eta) j := by
    intro j
    rw [conicColumns,map_veronese]
    congr 1
    funext k
    exact eval_sourceEval (T.U i) eta k
  simp_rw [he]
  exact hh

#print axioms no_polynomial_conic_relation_of_line_exclusion
#print axioms generic_no_quadric_open_of_line_exclusion
end M3NoConic
/- END ORIGINAL ConicLineReduction -/
/- BEGIN ORIGINAL DoubleBankMap -/
/-! Express a physical double bank H × R (both dimension two) by
linear operators from K² into R, using dual probes of a genuine
physical H basis. Matrix rank-one is preserved by this coordinate
map and independence of actual tests is preserved injectively. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

def doubleBankMap
    (H R:Submodule K (Fin 3→K)) (x y:Fin 3→K) :
    doubleBank H R→ₗ[K] ((Fin 2→K)→ₗ[K] R) where
  toFun A :=
    { toFun := fun v=>v 0 • ⟨rowApply x A.val,rowApply_mem_rowBank H R A.val A.property x⟩+
        v 1 • ⟨rowApply y A.val,rowApply_mem_rowBank H R A.val A.property y⟩
      map_add' := by
        intro a b
        simp [Pi.add_apply,add_smul]
        abel
      map_smul' := by
        intro c a
        simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul] }
  map_add' A B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change v 0 • rowApply x (A.val+B.val)+v 1 • rowApply y (A.val+B.val)=
      (v 0 • rowApply x A.val+v 1 • rowApply y A.val)+(v 0 • rowApply x B.val+v 1 • rowApply y B.val)
    simp [map_add,smul_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change v 0 • rowApply x (c • A.val)+v 1 • rowApply y (c • A.val)=
      c • (v 0 • rowApply x A.val+v 1 • rowApply y A.val)
    simp [map_smul,smul_add,smul_smul,mul_comm]

theorem doubleBankMap_val
    (H R:Submodule K (Fin 3→K)) (x y:Fin 3→K)
    (A:doubleBank H R) (v:Fin 2→K) :
    ((doubleBankMap H R x y A) v).val=rowApply (v 0 • x+v 1 • y) A.val := by
  funext k
  change v 0*rowApply x A.val k+v 1*rowApply y A.val k=
    rowApply (v 0 • x+v 1 • y) A.val k
  simp [rowApply,Matrix.vecMul,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem doubleBankMap_injective
    (H R:Submodule K (Fin 3→K)) (u v x y:Fin 3→K)
    (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (hx₀:dotProduct x u=1) (hx₁:dotProduct x v=0)
    (hy₀:dotProduct y u=0) (hy₁:dotProduct y v=1) :
    Function.Injective (doubleBankMap H R x y) := by
  intro A B he
  have hx:rowApply x A.val=rowApply x B.val := by
    have hh:=congrArg Subtype.val (LinearMap.congr_fun he (![1,0]:Fin 2→K))
    simpa [doubleBankMap_val] using hh
  have hy:rowApply y A.val=rowApply y B.val := by
    have hh:=congrArg Subtype.val (LinearMap.congr_fun he (![0,1]:Fin 2→K))
    simpa [doubleBankMap_val] using hh
  apply Subtype.ext
  rw [doubleBank_decomp H R u v x y hH hx₀ hx₁ hy₀ hy₁ A.val A.property,
      doubleBank_decomp H R u v x y hH hx₀ hx₁ hy₀ hy₁ B.val B.property,hx,hy]

theorem doubleBankMap_rank_le
    (H R:Submodule K (Fin 3→K)) (x y:Fin 3→K)
    (A:doubleBank H R) :
    Module.finrank K (doubleBankMap H R x y A).range≤Module.finrank K A.val.transpose.mulVecLin.range := by
  let B:=doubleBankMap H R x y A
  have he:((B.range).map R.subtype)≤A.val.transpose.mulVecLin.range := by
    rintro z ⟨w,⟨c,rfl⟩,rfl⟩
    refine ⟨c 0 • x+c 1 • y,?_⟩
    change A.val.transpose.mulVec _=(B c).val
    rw [doubleBankMap_val]
    funext j
    simp [rowApply,Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm]
  have hh:=Submodule.finrank_mono he
  rwa [← (Submodule.equivMapOfInjective R.subtype Subtype.val_injective B.range).finrank_eq] at hh

#print axioms doubleBankMap_val
#print axioms doubleBankMap_injective
#print axioms doubleBankMap_rank_le
end M3NoConic
/- END ORIGINAL DoubleBankMap -/
/- BEGIN ORIGINAL FullStationaryMasks -/

/-! A stationary code on the full output bank gives mutually orthogonal
actual coordinate projectors, and their native response can be factored
through the normalized physical mask. Unlike the sharp plane argument,
the target here is the entire nine-dimensional output. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Conductor M3Native M3SharpPlane M3PlaneFilter
variable {K J X Y Z:Type*} [Field K] [Fintype J] [Infinite K] [DecidableEq K]
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
variable [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem stationary_kernel_fibre_closed
    (p:J→X→ₗ[K] K) (hp:∀ j,p j≠0)
    (w:(J→K)→ₗ[K] Y) (D:Submodule K (J→K))
    (hD:∀ x, (∀ j,p j x≠0)→D.map (diagLin (fun j=>p j x))=w.ker) :
    ∃ x y:X,(∀ j,p j x≠0) ∧ (∀ j,p j y≠0) ∧
      (∀ i j,p i y/p i x=p j y/p j x ↔
          (p i x)⁻¹ • p i=(p j x)⁻¹ • p j) ∧
      (∀ l v,v∈D→fibreLin (fun j=>p j y/p j x) l v∈D) ∧
      (∀ l v,v∈w.ker→fibreLin (fun j=>p j y/p j x) l v∈w.ker) := by
  classical
  obtain ⟨x,y,hx,hy,hsep⟩:=exists_separating_masks p hp
  have hD₁:=hD x hx
  have hD₂:=hD y hy
  refine ⟨x,y,hx,hy,hsep,?_,?_⟩
  · intro l v hv
    exact fibrePart_mem D _ v hv (ratio_invariance D w.ker _ _ hx hD₁ hD₂) l
  · intro l v hv
    obtain ⟨z,hz,rfl⟩ := (show v∈D.map (diagLin (fun j=>p j x)) from hD₁.symm ▸ hv)
    rw [fibreLin_diagLin]
    rw [← hD₁]
    exact ⟨_,fibrePart_mem D _ z hz (ratio_invariance D w.ker _ _ hx hD₁ hD₂) l,rfl⟩

theorem stationary_projectors
    (w:(J→K)→ₗ[K] Y) (hw:Function.Surjective w)
    (t:J→K) (hker:∀ l v,v∈w.ker→fibreLin t l v∈w.ker) :
    ∃ P:K→Y→ₗ[K] Y,
      (∀ l v,P l (w v)=w (fibreLin t l v)) ∧
      (∀ l y,P l (P l y)=P l y) ∧
      (∀ l m,l≠m→∀ y,P l (P m y)=0) ∧
      (∀ y,∑ l∈Finset.univ.image t,P l y=y) := by
  classical
  choose P hP using fun l=>exists_quotientFibre_extension w t l (hker l)
  refine ⟨P,hP,?_,?_,?_⟩
  · intro l y
    obtain ⟨v,rfl⟩:=hw y
    rw [hP,hP]
    congr 1
    exact fibrePart_eq t (fibrePart t l v) l (fibrePart_supported t v l)
  · intro l m hl y
    obtain ⟨v,rfl⟩:=hw y
    rw [hP,hP]
    have hz:fibreLin t l (fibreLin t m v)=0 := by
      funext j
      change fibrePart t l (fibrePart t m v) j=0
      by_cases hj:t j=l
      · have hm:t j≠m := fun he=>hl (hj.symm.trans he)
        simp [fibrePart,hj,hm,hl]
      · simp [fibrePart,hj]
    rw [hz,map_zero]
  · intro y
    obtain ⟨v,rfl⟩:=hw y
    simp_rw [hP]
    rw [← map_sum]
    exact congrArg w (sum_fibrePart t v)

theorem stationary_source_fibres
    (f:Z→ₗ[K] (J→K)) (hf:Function.Injective f)
    (t:J→K) (hD:∀ l v,v∈f.range→fibreLin t l v∈f.range) :
    ∃ A:K→Z→ₗ[K] Z,
      (∀ l z,f (A l z)=fibreLin t l (f z)) ∧
      (∀ z,∑ l∈Finset.univ.image t,A l z=z) ∧
      Module.finrank K Z=∑ l:{l//l∈Finset.univ.image t},Module.finrank K (A l.val).range := by
  classical
  let A:=fun l=>sourceFibre f hf t l (hD l)
  have he:∀ l z,f (A l z)=fibreLin t l (f z) := fun l=>sourceFibre_coeff f hf t l (hD l)
  refine ⟨A,he,?_,?_⟩
  · intro z
    apply hf
    rw [map_sum]
    simp_rw [he]
    exact sum_fibrePart t (f z)
  · have hh:Module.finrank K Z=Module.finrank K f.range:=(LinearEquiv.ofInjective f hf).finrank_eq
    rw [hh,fibreSplit_finrank f.range t hD]
    apply Finset.sum_congr rfl
    intro l hl
    have hh := (Submodule.equivMapOfInjective f hf (A l.val).range).finrank_eq
    rw [sourceFibre_map_range f hf t l.val (hD l.val)] at hh
    exact hh.symm

/-- A fibre's mask is proportional to one representative mask. Hence
synthesis from any family with this mask varies by a scalar in the
probe direction. -/
theorem fibre_mask_factor
    (p:J→X→ₗ[K] K) (x y:X) (hx:∀ j,p j x≠0)
    (hsep:∀ i j,p i y/p i x=p j y/p j x ↔
      (p i x)⁻¹ • p i=(p j x)⁻¹ • p j)
    (w:(J→K)→ₗ[K] Y)
    (j₀:J) (z:X) (v:J→K) :
    w (fibreLin (fun j=>p j y/p j x) (p j₀ y/p j₀ x) (diagLin (fun j=>p j z) v)) =
      (p j₀ z / p j₀ x) •
      w (fibreLin (fun j=>p j y/p j x) (p j₀ y/p j₀ x) (diagLin (fun j=>p j x) v)) := by
  classical
  rw [← map_smul]
  congr 1
  funext j
  change fibrePart (fun j=>p j y/p j x) (p j₀ y/p j₀ x) (M3SharpPlane.diagMul (fun j=>p j z) v) j = ((p j₀ z / p j₀ x) • fibrePart (fun j=>p j y/p j x) (p j₀ y/p j₀ x) (M3SharpPlane.diagMul (fun j=>p j x) v)) j
  by_cases hj:p j y/p j x=p j₀ y/p j₀ x
  · have hh:=LinearMap.congr_fun ((hsep j j₀).mp hj) z
    change (p j x)⁻¹*p j z=(p j₀ x)⁻¹*p j₀ z at hh
    simp only [fibrePart,hj,if_true,M3SharpPlane.diagMul,Pi.smul_apply,smul_eq_mul]
    rw [div_eq_mul_inv]
    field_simp [hx j,hx j₀] at hh ⊢
    linear_combination hh * v j
  · simp [fibrePart,hj]

#print axioms stationary_kernel_fibre_closed
#print axioms stationary_projectors
#print axioms stationary_source_fibres
#print axioms fibre_mask_factor
end M3NoConic
/- END ORIGINAL FullStationaryMasks -/
/- BEGIN ORIGINAL FixedLineStationary -/
/-! Fixed second normal: a two-dimensional annihilating source family
can meet the kernel of every source projector of rank at most one.
The corresponding output projector must vanish on a full physical
rowline, leaving at most two rank-one maps to synthesize its dimension
three. This elementary argument is independent of the first-normal
choice or any geometric classification of rank-one subspaces. -/
open scoped BigOperators
namespace M3NoConic
open M3Conductor M3Native
variable {K J X Y:Type*} [Field K] [Fintype J]
variable [AddCommGroup X] [Module K X] [Module.Finite K X]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem low_rank_has_nonzero_kernel_on_two
    (R:Submodule K X) (hR:Module.finrank K R=2)
    (A:X→ₗ[K] X) (hA:Module.finrank K A.range≤1) :
    ∃ x∈R,x≠0 ∧ A x=0 := by
  let f:=A.domRestrict R
  have hle:f.range≤A.range := by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
  have hd:=Submodule.finrank_mono hle
  have hk:=LinearMap.finrank_range_add_finrank_ker f
  rw [hR] at hk
  have hn:f.ker≠⊥ := by
    intro he
    rw [he,finrank_bot,add_zero] at hk
    omega
  obtain ⟨x,hx,hx'⟩:=(Submodule.ne_bot_iff _).mp hn
  refine ⟨x.val,x.property,?_,LinearMap.mem_ker.mp hx⟩
  exact fun hz=>hx' (Subtype.ext hz)

theorem projection_sum_rank_budget
    (L:Submodule K Y) (P:J→Y→ₗ[K] Y)
    (hsum:∀ y∈L,∑ j,P j y=y) :
    Module.finrank K L≤∑ j,Module.finrank K (L.map (P j)) := by
  classical
  let f:L→ₗ[K] ((j:J)→↥(L.map (P j))) :=
    { toFun := fun x j=>⟨P j x.val,⟨x.val,x.property,rfl⟩⟩
      map_add' := by
        intro x y
        funext j
        apply Subtype.ext
        exact (P j).map_add x.val y.val
      map_smul' := by
        intro c x
        funext j
        apply Subtype.ext
        exact (P j).map_smul c x.val }
  have hf:Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hsum x.val x.property,← hsum y.val y.property]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg Subtype.val (congrFun he j)
  have he:=LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype] at he

theorem fixed_second_normal_stationary_impossible
    (R:Submodule K X) (hR:Module.finrank K R=2)
    (L:Submodule K Y) (hL:Module.finrank K L=3)
    (A:J→X→ₗ[K] X) (P:J→Y→ₗ[K] Y)
    (hA:∑ j,Module.finrank K (A j).range≤4)
    (hP:∀ j,Module.finrank K (L.map (P j))≤1)
    (hsum:∀ y∈L,∑ j,P j y=y)
    (hvanish:∀ j, (∃ x∈R,x≠0 ∧ A j x=0)→∀ y∈L,P j y=0) :
    False := by
  classical
  have hswap (j:J):2*Module.finrank K (L.map (P j))≤Module.finrank K (A j).range := by
    by_cases hj:Module.finrank K (A j).range≤1
    · have hzero:L.map (P j)=⊥ := by
        apply bot_unique
        rintro _ ⟨y,hy,rfl⟩
        rw [hvanish j (low_rank_has_nonzero_kernel_on_two R hR (A j) hj) y hy]
        exact Submodule.zero_mem _
      rw [hzero,finrank_bot]
      omega
    · have hle:=hP j
      omega
  have hb:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hswap j)
  rw [← Finset.mul_sum] at hb
  have hc:=projection_sum_rank_budget L P hsum
  rw [hL] at hc
  omega

#print axioms low_rank_has_nonzero_kernel_on_two
#print axioms projection_sum_rank_budget
#print axioms fixed_second_normal_stationary_impossible
end M3NoConic
/- END ORIGINAL FixedLineStationary -/
