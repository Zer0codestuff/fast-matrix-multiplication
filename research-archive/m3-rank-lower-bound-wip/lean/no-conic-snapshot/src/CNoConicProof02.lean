import CNoConicProof01
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import RestrictedConductor

/- BEGIN ORIGINAL LineCoordinates -/

/-! Elementary ground-field coordinate frame and the three quadratic
products on a nonconstant line. Independence of 1,t,t² follows from
the finite-subspace ratio lemma: dependence would make span(1,t)
invariant under t. No polynomial root or characteristic assumption
beyond algebraic closure of the ground field is needed. -/
open scoped BigOperators
namespace M3NoConic
variable {K L:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem span_pair_coordinates_independent
    (f:Fin 3→L) (x y:L)
    (hli:LinearIndependent K (![x,y]:Fin 2→L))
    (hspan:Submodule.span K (Set.range f)=Submodule.span K ({x,y}:Set L)) :
    ∃ a b:Fin 3→K,LinearIndependent K (![a,b]:Fin 2→Fin 3→K) ∧
      ∀ j,f j=a j • x+b j • y := by
  classical
  have hxy : Set.range (![x,y]:Fin 2→L)={x,y} := by
    ext z
    simp [or_comm,Fin.exists_fin_two]
  have h2:Module.finrank K (Submodule.span K (Set.range f))=2 := by
    rw [hspan,← hxy,finrank_span_eq_card hli,Fintype.card_fin]
  have hcoord (i:Fin 3):∃ a b:K,a • x+b • y=f i := by
    apply Submodule.mem_span_pair.mp
    rw [← hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose a b hab using hcoord
  refine ⟨a,b,?_,fun i=>(hab i).symm⟩
  have hcap (z:L) (hz:∀ i,f i∈K∙z) : Module.finrank K (Submodule.span K (Set.range f))≤1 := by
    have hh := Submodule.finrank_mono (show Submodule.span K (Set.range f)≤K∙z from
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hz i))
    by_cases hz0:z=0
    · rw [hz0,Submodule.span_zero_singleton,finrank_bot] at hh
      omega
    · rw [finrank_span_singleton hz0] at hh
      exact hh
  apply linearIndependent_fin2.mpr
  refine ⟨?_,?_⟩
  · intro hb0
    change b=0 at hb0
    have hh := hcap x (fun i=>Submodule.mem_span_singleton.mpr ⟨a i,by
      have he := hab i
      rw [hb0,Pi.zero_apply,zero_smul,add_zero] at he
      exact he⟩)
    omega
  · intro c hc
    change c • b=a at hc
    have hh := hcap (c • x+y) (fun i=>Submodule.mem_span_singleton.mpr ⟨b i,by
      rw [smul_add,smul_smul,mul_comm (b i),show c*b i=a i from congrFun hc i]
      exact hab i⟩)
    omega

theorem powers_one_t_tsq_independent (t:L) (ht:t∉K∙(1:L)) :
    LinearIndependent K (![1,t,t^2]:Fin 3→L) := by
  classical
  have ht0:t≠0 := by intro hz; exact ht (by rw [hz]; exact Submodule.zero_mem _)
  have hpair : LinearIndependent K (![1,t]:Fin 2→L) := by
    apply linearIndependent_fin2.mpr
    refine ⟨ht0,?_⟩
    intro c hc
    change c • t=1 at hc
    have hc0:c≠0 := by intro hz; rw [hz,zero_smul] at hc; exact zero_ne_one hc
    apply ht
    refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
    rw [← hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  let X:=Submodule.span K ({1,t}:Set L)
  letI : Module.Finite K X := Module.Finite.span_of_finite K (by simp)
  have hset : Set.range (![1,t]:Fin 2→L)={1,t} := by
    ext z
    simp [or_comm,Fin.exists_fin_two]
  have hX:Module.finrank K X=2 := by
    rw [show X=Submodule.span K ({1,t}:Set L) from rfl,← hset,finrank_span_eq_card hpair,Fintype.card_fin]
  have htsq : t^2∉X := by
    intro hs
    have hstable : ∀ z∈X,t*z∈X := by
      have he : X≤X.comap (extScale (K:=K) t) := by
        apply Submodule.span_le.mpr
        intro z hz
        simp at hz
        rcases hz with hz|hz
        · rw [hz]
          change t*1∈X
          rw [mul_one]
          exact Submodule.subset_span (by simp)
        · rw [hz]
          change t*t∈X
          simpa [pow_two] using hs
      exact fun z hz=>he hz
    obtain ⟨c,hc⟩ := finite_stable_ratio_ground X (by omega) t hstable
    exact ht (Submodule.mem_span_singleton.mpr ⟨c,by simpa [Algebra.smul_def] using hc.symm⟩)
  apply linearIndependent_finSucc'.mpr
  have hinit : Fin.init (![1,t,t^2]:Fin 3→L)=(![1,t]:Fin 2→L) := by funext i; fin_cases i <;> rfl
  rw [hinit,hset]
  exact ⟨hpair,htsq⟩

theorem three_line_products_independent
    (x y g g':L) (hx:x≠0) (hyx:y∉K∙x) (hg:g≠0) (hxy:x*g'=y*g) :
    LinearIndependent K (![x*g,y*g,y*g']:Fin 3→L) := by
  classical
  let t:=y/x
  have ht : t∉K∙(1:L) := by
    intro hn
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hn
    apply hyx
    have hh := congrArg (fun z:L=>z*x) hc
    rw [Algebra.smul_def] at hh
    change ((algebraMap K L c)*(1:L))*x=(y/x)*x at hh
    rw [mul_one,div_mul_cancel₀ _ hx] at hh
    exact Submodule.mem_span_singleton.mpr ⟨c,by simpa [Algebra.smul_def] using hh⟩
  have hli := powers_one_t_tsq_independent t ht
  have hprod:=extScale_injective (K:=K) (x*g) (mul_ne_zero hx hg)
  have hli' := hli.map' (extScale (K:=K) (x*g)) (LinearMap.ker_eq_bot.mpr hprod)
  have he : (extScale (K:=K) (x*g)) ∘ (![1,t,t^2]:Fin 3→L)=
      (![x*g,y*g,y*g']:Fin 3→L) := by
    funext j
    fin_cases j
    · simp [extScale]
    · change (x*g)*(y/x)=y*g
      field_simp
      <;> ring
    · change (x*g)*(y/x)^2=y*g'
      have hrel:g'=(y/x)*g := by
        apply mul_left_cancel₀ hx
        rw [hxy]
        field_simp
        <;> ring
      rw [hrel]
      field_simp
      <;> ring
  rwa [he] at hli'

#print axioms span_pair_coordinates_independent
#print axioms powers_one_t_tsq_independent
#print axioms three_line_products_independent
end M3NoConic
/- END ORIGINAL LineCoordinates -/
/- BEGIN ORIGINAL SourceLineMajority -/

/-! A moving normal on a physical source line with at least eleven
literal labels would have a growth-one coefficient span and hence
three native symmetric 2×2 tests supported on the remaining ≤10
labels. The near-minimum double-plane native obstruction excludes it. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
variable [Fintype I] [DecidableEq I]

def symTests (u v a b:Fin 3→K) : Fin 3→Matrix (Fin 3) (Fin 3) K :=
  ![Matrix.vecMulVec u a,Matrix.vecMulVec v a+Matrix.vecMulVec u b,Matrix.vecMulVec v b]

theorem symTests_independent (u v a b:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hab:LinearIndependent K (![a,b]:Fin 2→Fin 3→K)) :
    LinearIndependent K (symTests u v a b) := by
  obtain ⟨x₀,x₁,hx₀₀,hx₀₁,hx₁₀,hx₁₁⟩ := dual_pair u v huv
  obtain ⟨y₀,y₁,hy₀₀,hy₀₁,hy₁₀,hy₁₁⟩ := dual_pair a b hab
  classical
  let f : Matrix (Fin 3) (Fin 3) K→ₗ[K] (Fin 3→K) :=
    { toFun M := ![dotProduct (leftApply x₀ M) y₀,
        dotProduct (leftApply x₀ M) y₁,dotProduct (leftApply x₁ M) y₁]
      map_add' M N := by funext j; fin_cases j <;> simp [map_add,add_dotProduct]
      map_smul' c M := by funext j; fin_cases j <;> simp [map_smul,smul_dotProduct,smul_eq_mul] }
  have he : f ∘ symTests u v a b=Pi.basisFun K (Fin 3) := by
    funext j k
    fin_cases j <;> fin_cases k <;>
      simp [f,symTests,Pi.basisFun_apply,Pi.single_apply,leftApply_eq_vecMul,
        Matrix.vecMul_vecMulVec,Matrix.vecMul_add,add_dotProduct,smul_dotProduct,
        hx₀₀,hx₀₁,hx₁₀,hx₁₁,hy₀₀,hy₀₁,hy₁₀,hy₁₁,dotProduct_comm]
  apply LinearIndependent.of_comp f
  rw [he]
  exact (Pi.basisFun K (Fin 3)).linearIndependent

theorem independent_pair_annihilator (u v:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)) :
    ∃ r:Fin 3→K,r≠0 ∧ dotProduct r u=0 ∧ dotProduct r v=0 := by
  classical
  let H:=Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K))
  have h2:Module.finrank K H=2 := by rw [show H=Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K)) from rfl,finrank_span_eq_card huv,Fintype.card_fin]
  let R:=laneAnnihilator H
  have hh := laneAnnihilator_finrank H
  rw [h2,Fintype.card_fin] at hh
  have hne:R≠⊥ := by intro he; change Module.finrank K R+2=3 at hh; rw [he,finrank_bot] at hh; omega
  obtain ⟨r,hr,hr0⟩ := (Submodule.ne_bot_iff _).mp hne
  change dotLin r∈H.dualAnnihilator at hr
  refine ⟨r,hr0,?_,?_⟩
  · have hu:u∈H:=Submodule.subset_span ⟨(0:Fin 2),rfl⟩
    exact (Submodule.mem_dualAnnihilator (dotLin r)).mp hr u hu
  · have hv:v∈H:=Submodule.subset_span ⟨(1:Fin 2),rfl⟩
    exact (Submodule.mem_dualAnnihilator (dotLin r)).mp hr v hv

theorem symTests_double_plane_support
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (u v a b:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hab:LinearIndependent K (![a,b]:Fin 2→Fin 3→K))
    (G:Finset I) (hG:∀ k,∀ i∉G,T.alpha (symTests u v a b k) i=0) :
    11≤G.card := by
  classical
  let E:=Submodule.span K (Set.range (symTests u v a b))
  have h3:Module.finrank K E=3 := by
    rw [show E=Submodule.span K (Set.range (symTests u v a b)) from rfl,
      finrank_span_eq_card (symTests_independent u v a b huv hab),Fintype.card_fin]
  obtain ⟨p,hp,hpu,hpv⟩ := independent_pair_annihilator u v huv
  obtain ⟨r,hr,hra,hrb⟩ := independent_pair_annihilator a b hab
  have hcol : ∀ C∈E,leftApply p C=0 := by
    have hh : E≤(leftApply p).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases k <;> simp [symTests,leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,Matrix.vecMul_add,hpu,hpv]
    exact fun C hC=>LinearMap.mem_ker.mp (hh hC)
  have hrow : ∀ C∈E,leftApply r C.transpose=0 := by
    let F:Matrix (Fin 3) (Fin 3) K→ₗ[K] (Fin 3→K) :=
      (leftApply r).comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    have hh:E≤F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      change leftApply r (symTests u v a b k).transpose=0
      fin_cases k <;> simp [symTests,leftApply_eq_vecMul,Matrix.transpose_vecMulVec,
        Matrix.transpose_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_add,hra,hrb]
    exact fun C hC=>LinearMap.mem_ker.mp (hh hC)
  have hE : supported T.rotate G E := by
    intro C hC i hi
    let F:Matrix (Fin 3) (Fin 3) K→ₗ[K] K:=
      (LinearMap.proj i).comp T.alphaLin
    have hh:E≤F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact LinearMap.mem_ker.mpr (hG k i hi)
    exact LinearMap.mem_ker.mp (hh hC)
  exact native_double_plane_support_three_far h.rotate hI G E hE h3 p r hp hr hcol hrow

theorem source_line_normal_coefficients (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→L) (u v a b:Fin 3→K) (x y g g':L)
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=a j • g+b j • g') (hxy:x*g'=y*g)
    (i:I) :
    normalEvaluation (K:=K) eta f (T.U i)=
      (T.alpha (symTests u v a b 0) i) • (x*g)+
      (T.alpha (symTests u v a b 1) i) • (y*g)+
      (T.alpha (symTests u v a b 2) i) • (y*g') := by
  simp only [normalEvaluation,LinearMap.coe_mk,AddHom.coe_mk,hη,hf,Algebra.smul_def]
  simp [symTests,MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Matrix.add_apply,
    Matrix.vecMulVec_apply,map_sum,map_mul,map_add,Finset.sum_mul,Finset.mul_sum] 
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q hQ
  apply Finset.sum_congr rfl
  intro P hP
  linear_combination algebraMap K L (T.U i P Q)*algebraMap K L (b P)*algebraMap K L (u Q)*hxy

theorem moving_source_line_normal_excluded
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (eta f:Fin 3→L) (u v a b:Fin 3→K) (x y g g':L)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hab:LinearIndependent K (![a,b]:Fin 2→Fin 3→K))
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=a j • g+b j • g') (hxy:x*g'=y*g)
    (hx:x≠0) (hyx:y∉K∙x) (hg:g≠0)
    (G:Finset I) (hG:∀ i∈G,normalEvaluation (K:=K) eta f (T.U i)=0) :
    G.card≤10 := by
  classical
  let J := Finset.univ\G
  have hli := three_line_products_independent x y g g' hx hyx hg hxy
  have htest (i:I) (hi:i∈G) : ∀ k,T.alpha (symTests u v a b k) i=0 := by
    have hh := source_line_normal_coefficients T eta f u v a b x y g g' hη hf hxy i
    rw [hG i hi] at hh
    have he : (∑ k:Fin 3,T.alpha (symTests u v a b k) i • (![x*g,y*g,y*g']:Fin 3→L) k)=0 := by
      simpa [Fin.sum_univ_three] using hh.symm
    exact (Fintype.linearIndependent_iff.mp hli) _ he
  have hJ := symTests_double_plane_support h hI u v a b huv hab J
    (fun k i hi=>htest i (by simpa [J] using hi) k)
  have hjc:J.card=Fintype.card I-G.card := by simp [J,Finset.card_sdiff]
  omega

#print axioms symTests_independent
#print axioms independent_pair_annihilator
#print axioms symTests_double_plane_support
#print axioms source_line_normal_coefficients
#print axioms moving_source_line_normal_excluded
end M3NoConic
/- END ORIGINAL SourceLineMajority -/
/- BEGIN ORIGINAL PrimitiveHomogeneousRelation -/

/-! Primitive homogeneous polynomial relations on a homogeneous
polynomial matrix. Minimal total degree removes every common
irreducible divisor; the leading homogeneous component at that
degree remains a nonzero relation. No gcd-of-vector choice needed. -/
open scoped BigOperators
namespace M3NoConic
open MvPolynomial
variable {K σ J I:Type*} [Field K] [Fintype J] [Finite σ]

def relationVector (M:I→J→MvPolynomial σ K) (q:J→MvPolynomial σ K) : Prop :=
  q≠0 ∧ ∀ i, ∑ j,M i j*q j=0

theorem primitive_homogeneous_relation
    (M:I→J→MvPolynomial σ K) (m:ℕ)
    (hM:∀ i j,(M i j).IsHomogeneous m)
    (hex:∃ q,relationVector M q) :
    ∃ (n:ℕ) (q:J→MvPolynomial σ K),relationVector M q ∧
      (∀ j,(q j).IsHomogeneous n) ∧
      (∀ d:MvPolynomial σ K,d≠0→¬IsUnit d→∃ j,¬d∣q j) := by
  classical
  let P (n:ℕ) := ∃ q,relationVector M q ∧ ∀ j,(q j).totalDegree≤n
  have hP : ∃ n,P n := by
    obtain ⟨q,hq⟩ := hex
    refine ⟨∑ j,(q j).totalDegree,q,hq,?_⟩
    intro j
    exact Finset.single_le_sum (s:=Finset.univ) (f:=fun i:J=>(q i).totalDegree) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
  let n := Nat.find hP
  obtain ⟨q,hq,hqdeg⟩ := Nat.find_spec hP
  have htop : ∃ j,q j≠0 ∧ (q j).totalDegree=n := by
    by_cases hn:n=0
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hq.1
      refine ⟨j,hj,?_⟩
      have hh := hqdeg j
      omega
    · by_contra! hno
      have hless : ∀ j,(q j).totalDegree≤n-1 := by
        intro j
        by_cases hj:q j=0
        · simp [hj]
        · have hh := hqdeg j
          have hne := hno j hj
          omega
      have hh := Nat.find_min' hP (show P (n-1) from ⟨q,hq,hless⟩)
      change n≤n-1 at hh
      omega
  obtain ⟨j₀,hj₀,hjdeg⟩ := htop
  let q' : J→MvPolynomial σ K := fun j=>(q j).homogeneousComponent n
  have hq'0 : q'≠0 := by
    intro hzero
    have hh := congrFun hzero j₀
    change (q j₀).homogeneousComponent n=0 at hh
    rw [← hjdeg] at hh
    exact homogeneousComponent_totalDegree_ne_zero hj₀ hh
  have hq'hom : ∀ j,(q' j).IsHomogeneous n := fun j=>homogeneousComponent_isHomogeneous n (q j)
  have hq'rel : relationVector M q' := by
    refine ⟨hq'0,?_⟩
    intro i
    calc
      (∑ j,M i j*q' j) = ∑ j,(M i j*q j).homogeneousComponent (m+n) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [homogeneousComponent_mul_eq_of_totalDegree_le (hM i j).totalDegree_le (hqdeg j),
          homogeneousComponent_of_mem (hM i j)]
        simp [q',n]
      _ = 0 := by
        rw [← map_sum]
        rw [hq.2 i,map_zero]
  refine ⟨n,q',hq'rel,hq'hom,?_⟩
  intro d hd hdu
  by_contra! hdiv
  choose r hr using hdiv
  have hdpos : 0<d.totalDegree := by
    by_contra! hzero
    have he : d.totalDegree=0 := by omega
    have hc := (totalDegree_eq_zero_iff_eq_C (p:=d)).mp he
    have hcn : d.coeff 0≠0 := by intro hz; exact hd (by rw [hc,hz,map_zero])
    exact hdu (hc ▸ (isUnit_iff_ne_zero.mpr hcn).map C)
  have hr0:r≠0 := by
    intro hzero
    apply hq'0
    funext j
    rw [hr j,show r j=0 from congrFun hzero j,mul_zero]
    rfl
  have hrrel : relationVector M r := by
    refine ⟨hr0,?_⟩
    intro i
    have hh := hq'rel.2 i
    simp_rw [hr,mul_left_comm (M i _) d] at hh
    rw [← Finset.mul_sum] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd
  have hq'deg : ∀ j,(q' j).totalDegree≤n := fun j=>(hq'hom j).totalDegree_le
  obtain ⟨j₁,hj₁⟩ := Function.ne_iff.mp hr0
  have hdle : d.totalDegree+(r j₁).totalDegree≤n := by
    have hh := hq'deg j₁
    rw [hr j₁,totalDegree_mul_of_isDomain hd hj₁] at hh
    exact hh
  have hrdeg : ∀ j,(r j).totalDegree≤n-1 := by
    intro j
    by_cases hj:r j=0
    · simp [hj]
    · have hh := hq'deg j
      rw [hr j,totalDegree_mul_of_isDomain hd hj] at hh
      omega
  have hh := Nat.find_min' hP (show P (n-1) from ⟨r,hrrel,hrdeg⟩)
  change n≤n-1 at hh
  omega

#print axioms primitive_homogeneous_relation
end M3NoConic
/- END ORIGINAL PrimitiveHomogeneousRelation -/
/- BEGIN ORIGINAL SourceSpecialization -/

/-! Specialization at an irreducible polynomial divisor by passage to
the quotient's fraction field and its algebraic closure. The kernel
is exactly the divisor ideal; no numerical sampling is involved. -/
open scoped BigOperators
namespace M3NoConic
open MvPolynomial
universe u
variable {K:Type u} [Field K]

abbrev SourceRing (K:Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

theorem divisor_specialization (d:SourceRing K) (hd:Irreducible d) :
    ∃ (L:Type u) (hL:Field L), letI := hL
      ∃ (_:IsAlgClosed L) (ψ:SourceRing K→+* L),∀ p,ψ p=0↔d∣p := by
  let J := Ideal.span ({d}:Set (SourceRing K))
  letI : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (irreducible_iff_prime.mp hd)
  let R := SourceRing K ⧸ J
  let F := FractionRing R
  let L := AlgebraicClosure F
  let ψ : SourceRing K→+* L :=
    (algebraMap F L).comp ((algebraMap R F).comp (Ideal.Quotient.mk J))
  refine ⟨L,inferInstance,inferInstance,ψ,?_⟩
  intro p
  change algebraMap F L (algebraMap R F (Ideal.Quotient.mk J p))=0 ↔ _
  constructor
  · intro hp
    have hh : algebraMap R F (Ideal.Quotient.mk J p)=0 :=
      (algebraMap F L).injective (by simpa using hp)
    have hh' : Ideal.Quotient.mk J p=0 :=
      IsFractionRing.injective R F (by simpa using hh)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh')
  · intro hp
    have hh : Ideal.Quotient.mk J p=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hp)
    rw [hh,map_zero,map_zero]

noncomputable def sourceLinear (c:Fin 3→K) : SourceRing K := ∑ j,C (c j)*X j

theorem sourceLinear_homogeneous (c:Fin 3→K) : (sourceLinear c).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j hj
  exact (isHomogeneous_X K j).C_mul (c j)

theorem sourceLinear_coeff (c:Fin 3→K) (j:Fin 3) :
    (sourceLinear c).coeff (Finsupp.single j 1)=c j := by
  classical
  simp [sourceLinear,coeff_C_mul,coeff_X,Finsupp.single_left_inj (one_ne_zero : (1:ℕ)≠0)]

theorem sourceLinear_nonzero (c:Fin 3→K) (hc:c≠0) : sourceLinear c≠0 := by
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hc
  intro he
  have hh := congrArg (fun p:SourceRing K=>p.coeff (Finsupp.single j 1)) he
  rw [sourceLinear_coeff] at hh
  have he0 : (0:SourceRing K).coeff (Finsupp.single j 1)=0 := by simp
  rw [he0] at hh
  exact hj hh

theorem nonlinear_divisor_source_independent
    {L:Type*} [Field L] [Algebra K L]
    (ψ:SourceRing K→+* L) (d:SourceRing K)
    (hψ:∀ p,ψ p=0↔d∣p)
    (hC:∀ a,ψ (C a)=algebraMap K L a)
    (hd:2≤d.totalDegree) :
    LinearIndependent K (fun j:Fin 3=>ψ (X j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  by_contra hn
  have hc0:c≠0 := by intro he; apply hn; intro i; exact congrFun he i
  have hdiv : d∣sourceLinear c := (hψ _).mp (by
    simp [sourceLinear,map_sum,map_mul,hC,← Algebra.smul_def]
    exact hc)
  have hh := totalDegree_le_of_dvd_of_isDomain hdiv (sourceLinear_nonzero c hc0)
  have hbound := (sourceLinear_homogeneous c).totalDegree_le
  omega

#print axioms divisor_specialization
#print axioms sourceLinear_homogeneous
#print axioms sourceLinear_coeff
#print axioms sourceLinear_nonzero
#print axioms nonlinear_divisor_source_independent
end M3NoConic
/- END ORIGINAL SourceSpecialization -/
/- BEGIN ORIGINAL LinearSourceSpecialization -/

/-! A degree-one prime divisor that destroys linear independence of
the source coordinates creates exactly one physical linear relation.
Every nonzero linear relation is a constant multiple of the same
divisor, by the total-degree product identity. Thus the restricted
source has dimension two with an explicit pair of coordinate pivots. -/
open scoped BigOperators
namespace M3NoConic
open MvPolynomial M3Foundation M3Native
variable {K L:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem sourceLinear_divisor_constant_quotient
    (d:SourceRing K) (hd:d≠0) (hd1:d.totalDegree=1)
    (c:Fin 3→K) (hc:c≠0) (hdiv:d∣sourceLinear c) :
    ∃ a:K,a≠0 ∧ sourceLinear c=d*C a := by
  obtain ⟨r,hr⟩ := hdiv
  have hr0:r≠0 := by intro hz; exact sourceLinear_nonzero c hc (by rw [hr,hz,mul_zero])
  have hh := (sourceLinear_homogeneous c).totalDegree_le
  rw [hr,totalDegree_mul_of_isDomain hd hr0,hd1] at hh
  have hrdeg:r.totalDegree=0 := by omega
  have he := totalDegree_eq_zero_iff_eq_C.mp hrdeg
  refine ⟨r.coeff 0,?_,?_⟩
  · intro hn
    exact hr0 (by rw [he,hn,map_zero])
  · rwa [he] at hr

theorem linear_source_rank_two
    (ψ:SourceRing K→+* L) (d:SourceRing K) (hd:d≠0) (hd1:d.totalDegree=1)
    (hψ:∀ p,ψ p=0↔d∣p) (hC:∀ a,ψ (C a)=algebraMap K L a)
    (hnot:¬LinearIndependent K (fun j:Fin 3=>ψ (X j))) :
    Module.finrank K (Submodule.span K (Set.range fun j:Fin 3=>ψ (X j)))=2 := by
  classical
  let eta:Fin 3→L := fun j=>ψ (X j)
  let F:=bankMap (K:=K) eta
  have hrel (c:Fin 3→K) : F c=0↔d∣sourceLinear c := by
    rw [← hψ]
    change (∑ j,c j • eta j)=0 ↔ ψ (∑ j,C (c j)*X j)=0
    simp [map_sum,map_mul,hC,eta,Algebra.smul_def]
  obtain ⟨c,hc,⟨j,hj⟩⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hc0:c≠0 := fun hz=>hj (congrFun hz j)
  have hcF:c∈F.ker := LinearMap.mem_ker.mpr hc
  obtain ⟨a,ha,hae⟩ := sourceLinear_divisor_constant_quotient d hd hd1 c hc0 ((hrel c).mp hc)
  have hker:F.ker=K∙c := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      by_cases hv0:v=0
      · rw [hv0]; exact Submodule.zero_mem _
      obtain ⟨b,hb,hbe⟩ := sourceLinear_divisor_constant_quotient d hd hd1 v hv0
        ((hrel v).mp (LinearMap.mem_ker.mp hv))
      have he : C a*sourceLinear v=C b*sourceLinear c := by
        rw [hae,hbe]
        ring
      apply Submodule.mem_span_singleton.mpr
      refine ⟨b/a,?_⟩
      funext i
      have hh := congrArg (fun p:SourceRing K=>p.coeff (Finsupp.single i 1)) he
      simp only [coeff_C_mul,sourceLinear_coeff] at hh
      change (b/a)*c i=v i
      apply mul_left_cancel₀ ha
      calc
        a*(b/a*c i)=b*c i := by field_simp <;> ring
        _=a*v i := hh.symm
    · have hle:K∙c≤F.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr hcF
      exact Submodule.finrank_mono hle
  have hdim := LinearMap.finrank_range_add_finrank_ker F
  rw [hker,finrank_span_singleton hc0,bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  change Module.finrank K (Submodule.span K (Set.range eta))+1=3 at hdim
  change Module.finrank K (Submodule.span K (Set.range eta))=2
  omega

theorem source_pair_pivots (eta:Fin 3→L)
    (h2:Module.finrank K (Submodule.span K (Set.range eta))=2) :
    ∃ i j:Fin 3,eta i≠0 ∧ eta j∉K∙(eta i) ∧
      LinearIndependent K (![eta i,eta j]:Fin 2→L) ∧
      Submodule.span K (Set.range eta)=Submodule.span K ({eta i,eta j}:Set L) := by
  classical
  let H:=Submodule.span K (Set.range eta)
  letI : Module.Finite K (Submodule.span K (Set.range eta)):=Module.Finite.span_of_finite K (Set.finite_range eta)
  have hη:eta≠0 := by
    intro hz
    have hh : H=⊥ := by simp [H,hz,Set.range_const]
    change Module.finrank K H=2 at h2
    rw [hh,finrank_bot] at h2
    omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hη
  have hle:K∙(eta i)≤H := (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i,rfl⟩)
  have hex : ∃ j,eta j∉K∙(eta i) := by
    by_contra! hh
    have hle' : H≤K∙(eta i) := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hh j)
    have hdim := Submodule.finrank_mono hle'
    rw [finrank_span_singleton hi] at hdim
    change Module.finrank K H=2 at h2
    omega
  obtain ⟨j,hj⟩ := hex
  have hj0:eta j≠0 := fun hz=>hj (by rw [hz]; exact Submodule.zero_mem _)
  have hli : LinearIndependent K (![eta i,eta j]:Fin 2→L) := by
    apply linearIndependent_fin2.mpr
    refine ⟨hj0,?_⟩
    intro a ha
    change a • eta j=eta i at ha
    have ha0:a≠0 := by intro hz; rw [hz,zero_smul] at ha; exact hi ha.symm
    apply hj
    refine Submodule.mem_span_singleton.mpr ⟨a⁻¹,?_⟩
    rw [← ha,smul_smul,inv_mul_cancel₀ ha0,one_smul]
  refine ⟨i,j,hi,hj,hli,?_⟩
  have hset : Set.range (![eta i,eta j]:Fin 2→L)={eta i,eta j} := by
    ext z
    simp [Fin.exists_fin_two,or_comm]
  have hdim := finrank_span_eq_card hli
  rw [hset,Fintype.card_fin] at hdim
  apply (Submodule.eq_of_le_of_finrank_le ?_ (by omega)).symm
  apply Submodule.span_le.mpr
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact Submodule.subset_span ⟨i,rfl⟩
  · exact Submodule.subset_span ⟨j,rfl⟩

#print axioms sourceLinear_divisor_constant_quotient
#print axioms linear_source_rank_two
#print axioms source_pair_pivots
end M3NoConic
/- END ORIGINAL LinearSourceSpecialization -/
/- BEGIN ORIGINAL ConstantMajority -/

/-! Any majority component of a degenerate conic on a source line
has a fixed physical normal. Formation of the corresponding physical
two-dimensional thin test pencil is explicit. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
variable [Fintype I] [DecidableEq I]

theorem normalEvaluation_majority_small_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (eta f:Fin 3→L) (G:Finset I) (hG:∀ i∈G,normalEvaluation (K:=K) eta f (T.U i)=0)
    (hm:11≤G.card) : Module.finrank K (normalEvaluation (K:=K) eta f).range≤3 := by
  by_contra! hbig
  let F:=normalEvaluation (K:=K) eta f
  change 3<Module.finrank K F.range at hbig
  have hh := LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_matrix,Module.finrank_self,mul_one] at hh
  norm_num at hh
  have hK : Module.finrank K F.ker≤5 := by omega
  have hle : labelSpan (K:=K) T.U G≤F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hG i i.property)
  have hc := literalFiveCapacity_W h.rotate (by simp) (by simp) (by simp) hI G
    ((Submodule.finrank_mono hle).trans hK)
  omega

theorem flip_pair_linearIndependent {V:Type*} [AddCommGroup V] [Module K V]
    (x y:V) (hli:LinearIndependent K (![x,y]:Fin 2→V)) :
    LinearIndependent K (![y,x]:Fin 2→V) := by
  apply (linearIndependent_equiv' (Equiv.swap (0:Fin 2) 1) (f:=![x,y]) (g:=![y,x]) ?_).mpr hli
  funext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

theorem constant_normal_eval_identity
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→L) (u v b:Fin 3→K) (x y g:L)
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=b j • g)
    (hx:x≠0) (i:I) :
    normalEvaluation (K:=K) eta f (T.U i)=
      g*(T.alpha (Matrix.vecMulVec u b) i • x+T.alpha (Matrix.vecMulVec v b) i • y) := by
  let w:=y*g/x
  have hrel:x*w=y*g := by dsimp [w]; field_simp [hx] <;> ring
  have hfa:∀ j,f j=b j • g+(0:Fin 3→K) j • w := by
    intro j
    simpa using hf j
  have he:=source_line_normal_coefficients T eta f u v b 0 x y g w hη hfa hrel i
  have hα0:T.alpha 0 i=0:=by change T.alphaLin 0 i=0; simp
  simp [symTests,Matrix.vecMulVec_zero,hα0] at he
  rw [he]
  simp [Algebra.smul_def]
  ring

theorem constant_normal_line_equations
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→L) (u v b:Fin 3→K) (x y g:L)
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=b j • g)
    (hxy:LinearIndependent K (![x,y]:Fin 2→L)) (hg:g≠0)
    (i:I) (hi:normalEvaluation (K:=K) eta f (T.U i)=0) :
    T.alpha (Matrix.vecMulVec u b) i=0 ∧ T.alpha (Matrix.vecMulVec v b) i=0 := by
  have hh:=constant_normal_eval_identity T eta f u v b x y g hη hf (hxy.ne_zero 0) i
  rw [hi] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_left hg
  have he' : (∑ j:Fin 2,
      (![T.alpha (Matrix.vecMulVec u b) i,T.alpha (Matrix.vecMulVec v b) i]:Fin 2→K) j •
      (![x,y]:Fin 2→L) j)=0 := by
    simpa [Fin.sum_univ_two] using he
  have hz := (Fintype.linearIndependent_iff.mp hxy) _ he'
  exact ⟨hz 0,hz 1⟩

theorem majority_line_fixed_physical_normal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (eta f:Fin 3→L) (hf:f≠0)
    (hη2:Module.finrank K (Submodule.span K (Set.range eta))=2)
    (G:Finset I) (hm:11≤G.card)
    (hG:∀ i∈G,normalEvaluation (K:=K) eta f (T.U i)=0) :
    ∃ (u v b:Fin 3→K) (x y g:L),
      LinearIndependent K (![u,v]:Fin 2→Fin 3→K) ∧
      LinearIndependent K (![x,y]:Fin 2→L) ∧ b≠0 ∧ g≠0 ∧
      (∃ i j:Fin 3,x=eta i ∧ y=eta j ∧ eta i≠0 ∧ eta j∉K∙(eta i)) ∧
      (∀ j,eta j=u j • x+v j • y) ∧
      (∀ j,f j=b j • g) ∧
      (∀ i∈G,T.alpha (Matrix.vecMulVec u b) i=0 ∧ T.alpha (Matrix.vecMulVec v b) i=0) := by
  classical
  obtain ⟨i,j,hi,hj,hli,hspan⟩ := source_pair_pivots eta hη2
  obtain ⟨u,v,huv,hη⟩ := span_pair_coordinates_independent eta (eta i) (eta j) hli hspan
  have hsmall := normalEvaluation_majority_small_range h hI eta f G hG hm
  rcases low_normal_shadow_classification eta f hf i j hi hj hsmall with
    ⟨g,hg,hfspan⟩|⟨g,g',hg,hg',hxy,hli',hspan'⟩
  · choose b hb using fun j=>Submodule.mem_span_singleton.mp (hfspan j)
    have hb0:b≠0 := by
      intro hz
      apply hf
      funext j
      rw [← hb j,hz,Pi.zero_apply,zero_smul]
      rfl
    refine ⟨u,v,b,eta i,eta j,g,huv,hli,hb0,hg,⟨i,j,rfl,rfl,hi,hj⟩,hη,fun j=>(hb j).symm,?_⟩
    intro k hk
    exact constant_normal_line_equations T eta f u v b (eta i) (eta j) g hη
      (fun j=>(hb j).symm) hli hg k (hG k hk)
  · obtain ⟨b,a,hba,hf'⟩ := span_pair_coordinates_independent f g' g hli' hspan'
    have hab := flip_pair_linearIndependent b a hba
    have hfa : ∀ j,f j=a j • g+b j • g' := fun j=>by rw [hf',add_comm]
    have hh := moving_source_line_normal_excluded h hI eta f u v a b (eta i) (eta j) g g'
      huv hab hη hfa hxy hi hj hg G hG
    omega

#print axioms normalEvaluation_majority_small_range
#print axioms flip_pair_linearIndependent
#print axioms constant_normal_eval_identity
#print axioms constant_normal_line_equations
#print axioms majority_line_fixed_physical_normal
end M3NoConic
/- END ORIGINAL ConstantMajority -/
/- BEGIN ORIGINAL NormalTestGeometry -/

/-! The physical trace-annihilator of a normal-evaluation kernel is a
native test family with dimension equal to the scalar product shadow.
On a physical source line its column aggregate is exactly that line's
two-dimensional vector space, independent of the normal's degree. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
variable [Fintype I] [DecidableEq I]

def sourceDot (r:Fin 3→K) (eta:Fin 3→L) : L:=∑ j,r j • eta j

theorem sourceDot_line
    (r u v:Fin 3→K) (eta:Fin 3→L) (x y:L)
    (hη:∀ j,eta j=u j • x+v j • y) :
    sourceDot r eta=(dotProduct r u) • x+(dotProduct r v) • y := by
  simp only [sourceDot,hη,smul_add,smul_smul,Finset.sum_add_distrib,dotProduct,
    Finset.sum_smul]

theorem normalEvaluation_single_col
    (eta f:Fin 3→L) (r:Fin 3→K) (p:Fin 3) :
    normalEvaluation (K:=K) eta f (Matrix.vecMulVec (Pi.single p 1) r)=
      f p*sourceDot r eta := by
  classical
  simp only [normalEvaluation,LinearMap.coe_mk,AddHom.coe_mk,sourceDot,Algebra.smul_def,
    Matrix.vecMulVec_apply]
  rw [Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Pi.single_apply,apply_ite,mul_comm,mul_left_comm,mul_assoc]

def normalTestFamily (eta f:Fin 3→L) : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  normalTests (normalEvaluation (K:=K) eta f).ker

theorem normalTestFamily_finrank (eta f:Fin 3→L) :
    Module.finrank K (normalTestFamily (K:=K) eta f)=
      Module.finrank K (normalEvaluation (K:=K) eta f).range := by
  have hh := normalTests_finrank (normalEvaluation (K:=K) eta f).ker
  have he := LinearMap.finrank_range_add_finrank_ker (normalEvaluation (K:=K) eta f)
  rw [Module.finrank_matrix,Module.finrank_self,mul_one] at he
  norm_num at hh he
  change Module.finrank K (normalTestFamily (K:=K) eta f)+_ = 9 at hh
  omega

theorem normalTestFamily_supported
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→L) (G:Finset I) (hG:∀ i∈G,normalEvaluation (K:=K) eta f (T.U i)=0) :
    supported T.rotate (Finset.univ\G) (normalTestFamily (K:=K) eta f) := by
  intro C hC i hi
  have hiG : i∈G := by simpa using hi
  have hh := (mem_normalTests (normalEvaluation (K:=K) eta f).ker C).mp hC
  exact hh (T.U i) (LinearMap.mem_ker.mpr (hG i hiG))

theorem normalTestFamily_colAggregate
    (eta f:Fin 3→L) (hf:f≠0) (u v:Fin 3→K) (x y:L)
    (hxy:LinearIndependent K (![x,y]:Fin 2→L))
    (hη:∀ j,eta j=u j • x+v j • y) :
    colAggregate (normalTestFamily (K:=K) eta f)=Submodule.span K ({u,v}:Set (Fin 3→K)) := by
  classical
  let E:=normalTestFamily (K:=K) eta f
  let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
  let N:=(normalEvaluation (K:=K) eta f).ker
  have htrace (B:Matrix (Fin 3) (Fin 3) K) (p:Fin 3) (r:Fin 3→K) :
    traceLinearMap B (Matrix.vecMulVec (Pi.single p 1) r)=leftApply r B p := by
    change tracePairLin B (Matrix.vecMulVec (Pi.single p 1) r)=_
    rw [tracePairLin_outer,← leftApply_eq_vecMul]
    simp [dotProduct,Pi.single_apply]
  have hle : colAggregate E≤H := by
    apply Submodule.span_le.mpr
    rintro z ⟨B,hB,p,rfl⟩
    by_contra hn
    obtain ⟨l,hln,hl⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨r,hr⟩ := dotLin_surjective l
    have hu:dotProduct r u=0 := by
      have hh := LinearMap.mem_ker.mp (hl (show u∈H from Submodule.subset_span (by simp)))
      rw [← hr] at hh
      exact hh
    have hv:dotProduct r v=0 := by
      have hh := LinearMap.mem_ker.mp (hl (show v∈H from Submodule.subset_span (by simp)))
      rw [← hr] at hh
      exact hh
    have hsd:sourceDot r eta=0 := by rw [sourceDot_line r u v eta x y hη,hu,hv,zero_smul,zero_smul,add_zero]
    have hn' : Matrix.vecMulVec (Pi.single p 1) r∈N := by
      apply LinearMap.mem_ker.mpr
      rw [normalEvaluation_single_col,hsd,mul_zero]
    have hzero := (mem_normalTests N B).mp hB _ hn'
    rw [htrace] at hzero
    apply hln
    rw [← hr]
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hzero
  have hle' : H≤colAggregate E := by
    apply Submodule.span_le.mpr
    intro w hw
    by_contra hn
    obtain ⟨l,hln,hl⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨r,hr⟩ := dotLin_surjective l
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hf
    have hn' : Matrix.vecMulVec (Pi.single p 1) r∈N := by
      apply normalTests_detect
      intro B hB
      rw [htrace]
      have hh := LinearMap.mem_ker.mp (hl (show (fun j=>B j p)∈colAggregate E from
        Submodule.subset_span ⟨B,hB,p,rfl⟩))
      rw [← hr] at hh
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hh
    have he := LinearMap.mem_ker.mp hn'
    rw [normalEvaluation_single_col,sourceDot_line r u v eta x y hη] at he
    have hz := (mul_eq_zero.mp he).resolve_left hp
    have hz' : (∑ j:Fin 2,(![dotProduct r u,dotProduct r v]:Fin 2→K) j • (![x,y]:Fin 2→L) j)=0 := by
      simpa [Fin.sum_univ_two] using hz
    have hcoeff := (Fintype.linearIndependent_iff.mp hxy) _ hz'
    apply hln
    rw [← hr]
    simp at hw
    rcases hw with rfl|rfl
    · exact hcoeff 0
    · exact hcoeff 1
  exact le_antisymm hle hle'

#print axioms sourceDot_line
#print axioms normalEvaluation_single_col
#print axioms normalTestFamily_finrank
#print axioms normalTestFamily_supported
#print axioms normalTestFamily_colAggregate
end M3NoConic
/- END ORIGINAL NormalTestGeometry -/
