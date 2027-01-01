import RegularI5ThinEight
import RegularLargeEvalMatrix
import RegularEvalMaxTransport
/-! Single old-dependent moment with literal row rank one.
There are exactly thirteen complementary thin labels and eight
native labels on a fixed inner plane. The large eval-bank criterion
forces the common-row relation input to annihilate the entire
literal eight-label U bank. C's actual fixed-second stationary
exclusion applies to these physical supports with no conic premise. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem single_old_moment_rank_one_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I=21)
    (eta k u:Fin 3→K) (hk:k≠0) (hu:u≠0)
    (G:Finset I) (hG:G.card=16) (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hPlane:EvalPlaneCapacity T eta) (hCap:EvalPointCapacity T eta)
    (hNZ:∀ i,(T.U i).mulVec eta≠0) (hGen:RegularEvalMax T eta)
    (hRank:Module.finrank K (retainedRowProbe T (G.filter (fun i=>T.maskLin eta u i≠0)) k).range≤1):False:=by
  classical
  let H:=G.filter (fun i=>T.maskLin eta u i≠0)
  let Z:=G.filter (fun i=>T.maskLin eta u i=0)
  let P:=retainedRowProbe T H k
  have hZG:Z⊆G:=Finset.filter_subset _ _
  have hHG:H⊆G:=Finset.filter_subset _ _
  have hZ8:Z.card≤8:=by
    apply hPlane ((dotLin u).ker) (dotLin_kernel_finrank_two u hu) Z
    intro i hi
    change dotProduct u ((T.U i).mulVec eta)=0
    rw [←T.maskLin_dot]
    exact (Finset.mem_filter.mp hi).2
  have hPart:H.card+Z.card=G.card:=by
    simpa [H,Z] using (Finset.card_filter_add_card_filter_not (s:=G) (fun i=>T.maskLin eta u i≠0))
  have hH:H.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨i0,hi0⟩:=hH
  have hP0:P eta≠0:=by
    intro he
    have hh:=congrFun he i0
    change (if i0∈H then dotProduct k ((T.U i0).mulVec eta) else 0)=0 at hh
    rw [if_pos hi0,←T.maskLin_dot] at hh
    exact hm i0 (hHG hi0) hh
  have hEq:K∙P eta=P.range:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨eta,rfl⟩) (by rw [finrank_span_singleton hP0];exact hRank)
  obtain ⟨p,hp,hrow⟩:=literal_retained_row_rank_one_factors T eta k H ⟨i0,hi0⟩
    (fun i hi=>hm i (hHG hi)) (by rw [hEq])
  have hBig(i:I)(hi:i∉Z):Matrix.vecMul k (T.U i)∈K∙p:=by
    by_cases hI:i∈G
    · exact hrow i (Finset.mem_filter.mpr ⟨hI,fun he=>hi (Finset.mem_filter.mpr ⟨hI,he⟩)⟩)
    · rw [hU i hI];exact Submodule.zero_mem _
  have hThin:=exact_thin_row_capacity h.rotate hi.le k p hk hp Zᶜ
    (fun i hi=>hBig i (Finset.mem_compl.mp hi))
  rw [Finset.card_compl,hi] at hThin
  have hZ:Z.card=8:=by omega
  have hSmall(i:I)(hiz:i∈Z):Matrix.vecMul k (T.U i)∉K∙p:=by
    intro he
    have hI:i∉Zᶜ:=by simpa using hiz
    have hc:=exact_thin_row_capacity h.rotate (by omega) k p hk hp (insert i Zᶜ)
      (fun j hj=>by rcases Finset.mem_insert.mp hj with rfl|hj;exact he;exact hBig j (Finset.mem_compl.mp hj))
    rw [Finset.card_insert_of_notMem hI,Finset.card_compl,hi,hZ] at hc
    omega
  let S:=(dotLin p).ker
  have hS:Module.finrank K S=2:=dotLin_kernel_finrank_two p hp
  have hSup(x:Fin 3→K)(hx:x∈S)(i:I)(hi:i∉Z):T.alpha (Matrix.vecMulVec x k) i=0:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hBig i hi)
    rw [alpha_outer_eval,←hc,smul_dotProduct,show dotProduct p x=0 from hx,smul_zero]
  have hE:supported T.reverse Z (M3NoConic.thinFamily k S):=by
    intro C hC i hi
    obtain ⟨x,hx,rfl⟩:=M3NoConic.thinFamily_outer k hk S C hC
    change T.reverse.gamma (Matrix.vecMulVec k x) i=0
    rw [M3NoConic.reversed_thin_coeff_eq_alpha]
    exact hSup x hx i hi
  have hEff(i:I)(hi:i∈Z):coeffForm T.reverse (M3NoConic.thinFamily k S) i≠0:=by
    intro he
    apply hSmall i hi
    rw [←laneAnnihilator_twice (K∙p)]
    apply (Submodule.mem_dualAnnihilator (dotLin (Matrix.vecMul k (T.U i)))).mpr
    intro x hx
    have hxS:dotProduct p x=0:=by
      have hh:dotProduct x p=0:=(Submodule.mem_dualAnnihilator (dotLin x)).mp hx p (Submodule.mem_span_singleton_self p)
      rwa [dotProduct_comm]
    have hm:Matrix.vecMulVec k x∈M3NoConic.thinFamily k S:=by
      constructor
      · intro j;exact Submodule.mem_span_singleton.mpr ⟨x j,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
      · intro j;change (fun t=>k j*x t)∈S;exact S.smul_mem _ hxS
    have hh:=congrArg (fun F=>F ⟨Matrix.vecMulVec k x,hm⟩) he
    change T.reverse.gamma (Matrix.vecMulVec k x) i=0 at hh
    change dotProduct (Matrix.vecMul k (T.U i)) x=0
    rw [←alpha_outer_eval]
    rwa [M3NoConic.reversed_thin_coeff_eq_alpha] at hh
  have hCount:=M3NoConic.thinFamily_count h.reverse hi.le k hk S hS Z hE (by omega) hEff
  obtain ⟨_,hW,hV⟩:=hCount.resolve_right (fun he=>by omega)
  have hW5:Module.finrank K (activeU T.rotate.rotate Z)=5:=by
    have hh:=M3NoConic.transpose_labelSpan_finrank T.W Z
    exact hh ▸ hW
  have hWpoint:=M3NoConic.thinFamily_native_U_bank h.reverse k hk S hS Z hE
  have hWrow:rowOnlyBank (K∙k)≤activeU T.rotate.rotate Z:=
    M3NoConic.transpose_labelSpan_column_to_row T.W Z _ hWpoint
  have hVplane:∀ i∈Z,T.V i∈columnBank S:=by
    intro i hi
    simpa [MatrixTape.reverse] using hV i hi
  have hEval:∀ i∈Z,dotProduct u ((T.U i).mulVec eta)=0:=by
    intro i hi
    rw [←T.maskLin_dot]
    exact (Finset.mem_filter.mp hi).2
  have hCov:(evalOn (activeU T Z) eta).range≤(dotLin u).ker:=by
    rintro _ ⟨M,rfl⟩
    have hh:activeU T Z≤((dotLin u).comp (rightApply eta)).ker:=Submodule.span_le.mpr
      (by rintro _ ⟨i,rfl⟩;exact LinearMap.mem_ker.mpr (hEval i.val i.property))
    exact hh M.property
  have hEvalMax:=hGen Z ((Submodule.finrank_mono hCov).trans_eq (dotLin_kernel_finrank_two u hu))
  have hFixed:=literal_eight_eval_plane_rigid h hi.le Z hZ eta u hu hEvalMax hCap hNZ hEval
  have hUk:u∉K∙k:=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<Z.card by rw [hZ];decide)
    have hh:=hEval j hj
    rw [←hc,smul_dotProduct,smul_eq_mul,←T.maskLin_dot] at hh
    exact hu (by rw [←hc,(mul_eq_zero.mp hh).resolve_right (hm j (hZG hj)),zero_smul])
  obtain ⟨R,hR,huR,hDis⟩:=M3NoConic.complementary_rowplane_from_independent k u hk hu hUk
  obtain ⟨D⟩:=M3NoConic.exists_eight_stationary_frame h hi Z hZ k p hk hp S R hS hR rfl hDis hW5 hWrow hVplane
  apply M3NoConic.eight_fixed_stationary_exclusion h _ S R hS D u hu huR
  intro x hx i hi'
  have hI:i∈Z:=by simpa using hi'
  rw [alpha_outer_eval,hFixed i hI,zero_dotProduct]

#print axioms single_old_moment_rank_one_impossible
end M3Atoms
