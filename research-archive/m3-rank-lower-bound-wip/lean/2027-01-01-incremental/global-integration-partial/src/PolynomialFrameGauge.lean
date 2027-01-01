import FourReferenceGauge
import MMRank.GenericMatrixDirections
/-! An actual varying projectivity on one nonempty polynomial locus
gives a homogeneous polynomial gauge of degree four, obtained from
four fixed reference points. All reference cross equations are
polynomial identities by finite open-set avoidance. -/
open scoped Matrix BigOperators
namespace M3Atoms
open Matrix MvPolynomial
variable {K X I : Type*} [Field K] [Infinite K]

theorem frameGauge_map {R S : Type*} [CommRing R] [CommRing S] (g : R→+*S)
    (F : Matrix (Fin 3) (Fin 3) R) (f bInv : Fin 3→R)
    (W : Matrix (Fin 3) (Fin 3) R) :
    (frameGauge F f bInv W).map g=frameGauge (F.map g) (g∘f) (g∘bInv) (W.map g) := by
  have ha : F.adjugate.map g=(F.map g).adjugate := g.map_adjugate F
  have hb : (Matrix.diagonal (fun j=>(F.adjugate.mulVec f) j*bInv j)).map g =
      Matrix.diagonal (fun j=>((F.map g).adjugate.mulVec (g∘f)) j*(g∘bInv) j) := by
    ext i j
    by_cases hij : i=j
    · subst j
      rw [Matrix.map_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,map_mul,RingHom.map_mulVec,ha]
      rfl
    · simp [Matrix.diagonal_apply,hij]
  unfold frameGauge
  rw [Matrix.map_mul,Matrix.map_mul,hb]

/-- The projective relations in the hypothesis may use a different
invertible matrix at each eta. The output is one fixed polynomial
matrix, whose construction depends only on the four references. -/
theorem polynomial_frame_gauge_of_open [Fintype X]
    (p : MvPolynomial X K) (hp : p≠0)
    (V : Matrix (Fin 3) (Fin 3) K) (hV : V.det≠0)
    (b : Fin 3→K) (hb : ∀ i,b i≠0)
    (F : Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (f4 : Fin 3→MvPolynomial X K)
    (hF : ∀ i j,(F i j).IsHomogeneous 1)
    (hf4 : ∀ i,(f4 i).IsHomogeneous 1)
    (v : I→Fin 3→K) (u : I→Fin 3→MvPolynomial X K)
    (hmodel : ∀ eta : X→K,MvPolynomial.eval eta p≠0→
      ∃ A : Matrix (Fin 3) (Fin 3) K,∃ sigma : Fin 3→K,∃ s : K,
        A.det≠0∧(∀ j,sigma j≠0)∧s≠0∧
        F.map (MvPolynomial.eval eta)=A*V*Matrix.diagonal sigma∧
        (fun j=>MvPolynomial.eval eta (f4 j))=s•A.mulVec (V.mulVec b)∧
        (∀ i,∃ r : K,(fun j=>MvPolynomial.eval eta (u i j))=r•A.mulVec (v i))) :
    ∃ P : Matrix (Fin 3) (Fin 3) (MvPolynomial X K),
      P.det≠0∧(∀ i j,(P i j).IsHomogeneous 4)∧
      (∀ i r s,u i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
        (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*u i s) := by
  let P := frameGauge F f4 (fun i=>MvPolynomial.C ((b i)⁻¹)) (V⁻¹.map MvPolynomial.C)
  have hP (q : X→K) (hq : MvPolynomial.eval q p≠0) :
      ∃ A : Matrix (Fin 3) (Fin 3) K,∃ a : K,A.det≠0∧a≠0∧
        P.map (MvPolynomial.eval q)=a•A∧
        ∀ i,∃ r : K,(fun j=>MvPolynomial.eval q (u i j))=r•A.mulVec (v i) := by
    obtain ⟨A,sigma,s,hA,hsigma,hs,heF,hef4,hu⟩ := hmodel q hq
    obtain ⟨a,ha,hframe⟩ := frameGauge_eq_scalar A V (F.map (MvPolynomial.eval q))
      (fun j=>MvPolynomial.eval q (f4 j)) b sigma s hA hV hb hsigma hs heF hef4
    refine ⟨A,a,hA,ha,?_,hu⟩
    change (frameGauge F f4 _ _).map (MvPolynomial.eval q)=a•A
    rw [frameGauge_map]
    simpa [Function.comp_def,Matrix.map_map] using hframe
  have hd : P.det≠0 := by
    intro hz
    obtain ⟨q,hq⟩ := MMRank.exists_eval_all_ne_zero (fun _:Unit=>p) (fun _=>hp)
    obtain ⟨A,a,hA,ha,hPq,_⟩ := hP q (hq ())
    have hdet : (P.map (MvPolynomial.eval q)).det=0 := by
      change ((MvPolynomial.eval q).mapMatrix P).det=0
      rw [←RingHom.map_det,hz,map_zero]
    rw [hPq,Matrix.det_smul] at hdet
    exact (mul_ne_zero (pow_ne_zero _ ha) hA) hdet
  refine ⟨P,hd,frameGauge_homogeneous F f4 _ _ hF hf4,?_⟩
  intro i r s
  by_contra hn
  let D := u i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s -
    (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*u i s
  have hD : D≠0 := sub_ne_zero.mpr hn
  obtain ⟨q,hq⟩ := MMRank.exists_eval_all_ne_zero (fun _:Unit=>p*D) (fun _=>mul_ne_zero hp hD)
  have hq' := hq ()
  rw [map_mul] at hq'
  obtain ⟨A,a,hA,ha,hPq,hu⟩ := hP q (mul_ne_zero_iff.mp hq').1
  obtain ⟨w,hw⟩ := hu i
  have hv (j : Fin 3) : MvPolynomial.eval q ((P.mulVec (fun j=>MvPolynomial.C (v i j))) j)=
      a*(A.mulVec (v i)) j := by
    rw [RingHom.map_mulVec,hPq,Matrix.smul_mulVec]
    simp [Function.comp_def]
  have hu' (j : Fin 3) : MvPolynomial.eval q (u i j)=w*(A.mulVec (v i)) j := congrFun hw j
  apply (mul_ne_zero_iff.mp hq').2
  unfold D
  rw [map_sub,map_mul,map_mul,hv,hv,hu',hu']
  ring

#print axioms frameGauge_map
#print axioms polynomial_frame_gauge_of_open
end M3Atoms
