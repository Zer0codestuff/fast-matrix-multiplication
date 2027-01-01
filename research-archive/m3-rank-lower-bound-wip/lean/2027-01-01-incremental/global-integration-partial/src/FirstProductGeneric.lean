import FirstKernelPolynomial

/-! The first product space is represented by products of a
polynomial kernel basis with the three literal mask columns. Its
generic dimension is another polynomial matrix rank, so source
specialization may preserve both d and e simultaneously. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor MvPolynomial Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem literal_mask_basis_span
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) :
    Submodule.span K (Set.range fun p:Fin 3=>fun i=>(T.U i).mulVec eta p)=T.maskSpace eta := by
  let m:Fin 3→I→K:=fun p i=>(T.U i).mulVec eta p
  have hm(p:Fin 3):m p=T.maskLin eta (Pi.single p 1) := by
    funext i
    rw [T.maskLin_dot,single_dotProduct,one_mul]
  change Submodule.span K (Set.range m)=T.maskSpace eta
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨p,rfl⟩
    exact ⟨Pi.single p 1,(hm p).symm⟩
  · rintro w ⟨u,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨u,?_⟩
    funext i
    rw [T.maskLin_dot]
    simp [m,dotProduct,Pi.smul_apply,smul_eq_mul]

theorem productSpan_from_generators
    {A B:Type*} (a:A→I→K) (b:B→I→K) :
    productSpan (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b))=
      Submodule.span K (Set.range fun p:A×B=>a p.1*b p.2) := by
  rw [productSpan_eq_mul,Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨j,rfl⟩,z,⟨k,rfl⟩,rfl⟩
    exact ⟨(j,k),rfl⟩
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨a j,⟨j,rfl⟩,b k,⟨k,rfl⟩,rfl⟩

def firstProductPoly
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) {r:Nat}
    (q:Fin r→ResponseUnknown I→MvPolynomial (Fin 3) K) (i:I) (p:Fin 3×Fin r) :
    MvPolynomial (Fin 3) K :=
  physicalMaskPolynomial T i p.1*q p.2 (Sum.inl i)

theorem first_product_poly_span
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) {r:Nat}
    (q:Fin r→ResponseUnknown I→MvPolynomial (Fin 3) K)
    (hD:Submodule.span K (Set.range fun k:Fin r=>secondWord (fun j=>MvPolynomial.eval eta (q k j)))=
      T.conductorD eta) :
    Submodule.span K (Set.range (specializedColumns (firstProductPoly T q) eta))=
      T.conductorE eta := by
  let a:Fin 3→I→K:=fun p i=>(T.U i).mulVec eta p
  let b:Fin r→I→K:=fun k=>secondWord (fun j=>MvPolynomial.eval eta (q k j))
  have he: specializedColumns (firstProductPoly T q) eta=(fun p:Fin 3×Fin r=>a p.1*b p.2) := by
    funext p i
    simp [specializedColumns,firstProductPoly,physicalMaskPolynomial_eval,a,b,secondWord]
  rw [he,←productSpan_from_generators,show Submodule.span K (Set.range a)=T.maskSpace eta from literal_mask_basis_span T eta,
    show Submodule.span K (Set.range b)=T.conductorD eta from hD]
  rfl

theorem first_product_dimension_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) :
    ∃ (d e:Nat) (q:Fin d→ResponseUnknown I→MvPolynomial (Fin 3) K)
      (p:MvPolynomial (Fin 3) K),p≠0 ∧
      (∀ k i,∑ j,firstKernelPoly T i j*q k j=0) ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        Module.finrank K (T.conductorD eta)=d∧
        Module.finrank K (T.conductorE eta)=e∧
        Submodule.span K (Set.range fun k:Fin d=>secondWord (fun j=>MvPolynomial.eval eta (q k j)))=
          T.conductorD eta := by
  obtain ⟨d,q,p,hp,hnull,hOpen⟩:=first_conductor_dimension_open h
  obtain ⟨s,hs,hS⟩:=polynomial_column_span_open (firstProductPoly T q)
  let e:=Module.finrank (PolyFraction (Fin 3) K)
    (Submodule.span (PolyFraction (Fin 3) K) (Set.range (symbolicColumns (firstProductPoly T q))))
  refine ⟨d,e,q,p*s,mul_ne_zero hp hs,hnull,?_⟩
  intro eta hη
  rw [map_mul] at hη
  obtain ⟨hD,hspan⟩:=hOpen eta (mul_ne_zero_iff.mp hη).1
  have he:=hS eta (mul_ne_zero_iff.mp hη).2
  rw [first_product_poly_span T eta q hspan] at he
  exact ⟨hD,he,hspan⟩

set_option pp.fullNames true
#print axioms literal_mask_basis_span
#print axioms productSpan_from_generators
#print axioms first_product_poly_span
#print axioms first_product_dimension_open
end M3Integration
