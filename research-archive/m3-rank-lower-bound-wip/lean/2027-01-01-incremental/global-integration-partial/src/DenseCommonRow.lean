import DenseNormalizedSource
import RationalCommonRow
import E5CommonRowWitness

/-! Obtain rational common-row response data directly from the
verified dense normalized-source family. Every specialized native
B_j is unchanged by normalization, so the verified e5 theorem
gives the common row for the literal polynomial kernel vectors. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem FixedGenericProfile.rational_e5_common_row
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (ht:P.t=1) (he:5≤P.e) (k0:Fin P.t) :
    ∃ (f:Fin 3→PolyFraction (Fin 3) K) (L:MatThree (PolyFraction (Fin 3) K)),
      f≠0∧L.det≠0∧
      ∀ p s q,algebraMap (MvPolynomial (Fin 3) K) (PolyFraction (Fin 3) K)
        (P.secondPoly k0 (Sum.inr (p,s,q)))=L s p*f q := by
  let Good:((Fin 3→K)→Prop):=fun eta=>NormalizedSourceAt T eta∧eval eta P.p≠0
  let B:Fin 3→Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K):=
    fun p=>Matrix.of fun s q=>P.secondPoly k0 (Sum.inr (p,s,q))
  have hDense:PolynomiallyDense Good:=P.dense_source hm hi hAtoms
  apply rational_common_row_of_dense B Good hDense
  intro eta hη
  obtain ⟨⟨c,u0,hc,⟨src⟩⟩,hp⟩:=hη
  obtain ⟨hLI,hspan⟩:=P.secondSpans eta hp
  let x:ResponseUnknown I→K:=fun j=>eval eta (P.secondPoly k0 j)
  have hx:x∈(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker:=hspan ▸ Submodule.subset_span ⟨k0,rfl⟩
  let w:=secondWord x
  have hw:w∈T.secondZ eta:=secondWord_of_polynomial_kernel T eta x hx
  have hw0:w≠0 := by
    intro hz
    let e:=secondKernelWordEquiv hm.1 eta
    have hh:e ⟨x,hx⟩=0:=Subtype.ext hz
    have hxx: (⟨x,hx⟩:(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker)=0 :=
      e.injective (hh.trans (map_zero e).symm)
    exact hLI.ne_zero k0 (congrArg (fun z:(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker=>z.val) hxx)
  let z':(T.rescaleU c).secondZ eta:=⟨(wordScale c hc) w,by
    rw [conductorZ_rescale_map T eta c hc]
    exact ⟨w,hw,rfl⟩⟩
  have hz':z'.val≠0:=fun hh=>hw0 ((wordScale c hc).injective (hh.trans (map_zero (wordScale c hc)).symm))
  have hE:5≤Module.finrank K ((T.rescaleU c).conductorE eta):=by
    rw [(P.normalized_dimensions eta hp c hc).2.1]
    exact he
  obtain ⟨f,L,hf,hfe,hL,hform,hzero⟩:=
    src.hm.1.second_common_row_witness_of_e_five eta src.heta src.h1 src.hnz z' hz' hE
  have hBx:=(secondKernelPoly_eval_iff T eta x).mp hx
  have hrep(p:Fin 3):(src.hm.1.secondRep eta (Pi.single p 1) z').val=secondBank x p := by
    apply src.hm.1.betaLin_injective
    funext i
    rw [src.hm.1.beta_secondRep,MatrixTape.betaLin_apply,T.rescaleU_beta,hBx.1]
    change (T.rescaleU c).maskLin eta (Pi.single p 1) i*z'.val i=(T.U i).mulVec eta p*secondWord x i
    rw [T.rescaleU_mask,T.maskLin_dot,single_dotProduct,one_mul]
    change ((c i)⁻¹*(T.U i).mulVec eta p)*(c i*w i)=(T.U i).mulVec eta p*w i
    field_simp [hc i]
  refine ⟨f,L,hf,hL,?_⟩
  intro p s q
  have hh:=hform (Pi.single p 1)
  rw [hrep,Matrix.mulVec_single_one] at hh
  have hj:=congrFun (congrFun hh s) q
  change eval eta (P.secondPoly k0 (Sum.inr (p,s,q)))=L s p*f q at hj
  exact hj

set_option pp.fullNames true
#print axioms FixedGenericProfile.rational_e5_common_row
end M3Integration
