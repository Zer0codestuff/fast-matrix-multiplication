import DenseNormalizedSource
import FirstConductorIntegration
import DyadMDS
import StationMaskCoordinates

/-! Return the actual zero-free first-conductor product to the
original unscaled literal tape before symbolic differentiation.
The normalized generic source supplies only geometric guards; exact
word scaling transports the complete product subspaces. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem zero_station_nozero_before_normalize
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hnone:∀ G:Finset I,¬ CAtom T G) (c:I→K) (hc:∀ i,c i≠0)
    (u0:Fin 3→K) (src:LowAtomNormalizedSource (T.rescaleU c) eta u0) :
    ∀ m∈T.maskSpace eta,∀ d∈T.conductorD eta,m≠0→d≠0→m*d≠0 := by
  let T':=T.rescaleU c
  have hno':∀ G:Finset I,¬ CAtom T' G:=by
    intro G hG
    have hh:G∈cAtoms T':=(mem_cAtoms T' G).mpr hG
    rw [show T'=T.rescaleU c from rfl,(rescaleU_cAtoms T c hc).1] at hh
    exact hnone G ((mem_cAtoms T G).mp hh)
  obtain ⟨_,_,hpt,hmeet⟩:=actual_zeroStation_base_guards src.hm src.hI eta u0 src.heta src.hn src.hdir src.hcol src.hray
  have hzero:=zero_station_conductor_nozero src.hm.1 (by decide) (by decide) eta src.heta u0 src.hn hpt hmeet hno'
  intro m hm d hd hm0 hd0 hz
  let f:=wordScale (fun i=>(c i)⁻¹) (fun i=>inv_ne_zero (hc i))
  let g:=wordScale (fun i=>c i*c i) (fun i=>mul_ne_zero (hc i) (hc i))
  have hm':f m∈T'.maskSpace eta:=by
    rw [show T'=T.rescaleU c from rfl,maskSpace_rescale_map T eta c hc]
    exact ⟨m,hm,rfl⟩
  have hd':g d∈T'.conductorD eta:=by
    rw [show T'=T.rescaleU c from rfl,conductorD_rescale_map T eta c hc]
    exact ⟨d,hd,rfl⟩
  apply hzero _ hm' _ hd'
    (fun h=>hm0 (f.injective (h.trans (map_zero f).symm)))
    (fun h=>hd0 (g.injective (h.trans (map_zero g).symm)))
  funext i
  have hi:=congrFun hz i
  change (c i)⁻¹*m i*(c i*c i*d i)=0
  have he:(c i)⁻¹*m i*(c i*c i*d i)=c i*(m i*d i):=by field_simp [hc i] <;> ring
  change m i*d i=0 at hi
  rw [he,hi,mul_zero]

def profileFirstPoly3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hd:P.d=3) : Fin 3→I→MvPolynomial (Fin 3) K :=
  fun j i=>P.firstPoly (Fin.cast hd.symm j) (Sum.inl i)

theorem profileFirstPoly3_span
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3)
    (eta:Fin 3→K) (he:eval eta P.p≠0) :
    Submodule.span K (Set.range fun j:Fin 3=>fun i=>eval eta (profileFirstPoly3 P hd j i))=T.conductorD eta := by
  rw [←P.firstSpans eta he]
  congr 1
  ext w
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.cast hd.symm j,rfl⟩
  · rintro ⟨j,rfl⟩
    refine ⟨Fin.cast hd j,?_⟩
    funext i
    simp [profileFirstPoly3,secondWord]

theorem evalBank_coordinate_span {F:Type*} [Field F] (b:I→Fin 3→F) :
    (evalBank b).range=Submodule.span F (Set.range fun j:Fin 3=>fun i=>b i j) := by
  apply le_antisymm
  · rintro w ⟨u,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨u,?_⟩
    funext i
    simp [evalBank,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
  · apply Submodule.span_le.mpr
    rintro w ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    funext i
    change dotProduct (b i) (Pi.single j 1)=b i j
    rw [dotProduct_single,mul_one]

theorem profileFirstPoly3_ground_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3) (he:P.e=5)
    (h:T.BrentExact) (hnone:∀ G:Finset I,¬ CAtom T G) :
    ∀ eta:Fin 3→K,(NormalizedSourceAt T eta∧eval eta P.p≠0)→
      (∀ x y:Fin 3→K,x≠0→y≠0→
        evalBank (specializedColumns (fun p i=>physicalMaskPolynomial T i p) eta) x*
        evalBank (specializedColumns (profileFirstPoly3 P hd) eta) y≠0) ∧
      Module.finrank K (dyadCode
        (specializedColumns (fun p i=>physicalMaskPolynomial T i p) eta)
        (specializedColumns (profileFirstPoly3 P hd) eta))=5 := by
  intro eta hη
  obtain ⟨⟨c,u0,hc,⟨src⟩⟩,hp⟩:=hη
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let b:=specializedColumns (profileFirstPoly3 P hd) eta
  have ha:specializedColumns (fun p i=>physicalMaskPolynomial T i p) eta=a:=by
    funext i p
    exact physicalMaskPolynomial_eval T eta i p
  rw [ha]
  have hAr:(evalBank a).range=T.maskSpace eta:=by rw [evalBank_mask_eq];rfl
  have hBr:(evalBank b).range=T.conductorD eta:=by
    rw [evalBank_coordinate_span]
    exact profileFirstPoly3_span P hd eta hp
  have haI:Function.Injective (evalBank a):=by
    rw [evalBank_mask_eq]
    exact exact_maskLin_injective_fin3 T h eta src.heta
  have hbI:Function.Injective (evalBank b):=by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=(evalBank b).finrank_range_add_finrank_ker
    rw [hBr,(P.constant eta hp).1,hd,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  refine ⟨?_,?_⟩
  · intro x y hx hy
    apply zero_station_nozero_before_normalize T eta hnone c hc u0 src
    · rw [←hAr];exact ⟨x,rfl⟩
    · rw [←hBr];exact ⟨y,rfl⟩
    · intro hz;apply hx;exact haI (hz.trans (map_zero _).symm)
    · intro hz;apply hy;exact hbI (hz.trans (map_zero _).symm)
  · unfold dyadCode
    rw [hAr,hBr]
    exact (P.constant eta hp).2.1.trans he

set_option pp.fullNames true
#print axioms zero_station_nozero_before_normalize
#print axioms profileFirstPoly3_span
#print axioms evalBank_coordinate_span
#print axioms profileFirstPoly3_ground_data
end M3Integration
