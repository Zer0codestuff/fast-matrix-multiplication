import RegularAtomSixBank
import RegularI5LiteralInactive
import RegularJordanRulingTerminal
/-! A fixed I5 projected binary half-bank has full left aggregate
three even when a single retained responder is literally inactive.
The extra absent dyad costs just one possible supported label; the
station-supported-six lemma accounts for it explicitly. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanBinaryCut : Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun M:=fun p q=>M (jordanAxes p) (jordanAxes q)
  map_add' X Y:=rfl
  map_smul' t X:=rfl

def jordanBinaryLiftRaw (M:Matrix (Fin 2) (Fin 2) K):Matrix (Fin 3) (Fin 3) K:=
  ![![0,0,0],![0,M 0 0,M 0 1],![0,M 1 0,M 1 1]]

def jordanBinaryLift : Matrix (Fin 2) (Fin 2) K→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun := jordanBinaryLiftRaw
  map_add' X Y:=by
    ext p q
    change jordanBinaryLiftRaw (X+Y) p q=jordanBinaryLiftRaw X p q+jordanBinaryLiftRaw Y p q
    fin_cases p <;>fin_cases q <;>simp [jordanBinaryLiftRaw,Matrix.add_apply]
  map_smul' t X:=by
    ext p q
    change jordanBinaryLiftRaw (t•X) p q=t*jordanBinaryLiftRaw X p q
    fin_cases p <;>fin_cases q <;>simp [jordanBinaryLiftRaw,Matrix.smul_apply,smul_eq_mul]

theorem jordanBinaryLift_apply (M:Matrix (Fin 2) (Fin 2) K)(p q:Fin 3):jordanBinaryLift M p q=jordanBinaryLiftRaw M p q:=rfl

theorem jordanBinaryCut_apply (M:Matrix (Fin 3) (Fin 3) K)(p q:Fin 2):jordanBinaryCut M p q=M (jordanAxes p) (jordanAxes q):=rfl

theorem jordanBinaryCut_lift (M:Matrix (Fin 2) (Fin 2) K):jordanBinaryCut (jordanBinaryLift M)=M:=by
  ext p q
  fin_cases p <;>fin_cases q <;>rfl

theorem jordanBinaryLift_injective : Function.Injective (jordanBinaryLift (K:=K)):=by
  intro A B he
  have hh:=congrArg jordanBinaryCut he
  rwa [jordanBinaryCut_lift,jordanBinaryCut_lift] at hh

theorem jordanBinaryLift_cut_of_edges_zero (M:Matrix (Fin 3) (Fin 3) K)
    (hr:∀ q,M 0 q=0) (hc:∀ p,M p 0=0):jordanBinaryLift (jordanBinaryCut M)=M:=by
  ext p q
  fin_cases p <;>fin_cases q <;>first|rfl|exact (hr _).symm|exact (hc _).symm

theorem jordanBinary_gamma_pair
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (C:Matrix (Fin 2) (Fin 2) K) (i:I):
    T.gamma (jordanBinaryLift C) i=tracePairLin C (jordanBinaryCut (T.W i)):=by
  simp [MatrixTape.gamma,tracePairLin,Fin.sum_univ_three,Fin.sum_univ_two,
    jordanBinaryCut_apply,jordanBinaryLift_apply,jordanBinaryLiftRaw,jordanAxes] <;>ring

theorem jordanBinaryOldTest (a s:Fin 3→K)
    (ha:a 0=0) (hs:s 0=0):Matrix.vecMulVec a s∈(jordanBinaryLift (K:=K)).range:=by
  refine ⟨jordanBinaryCut (Matrix.vecMulVec a s),?_⟩
  apply jordanBinaryLift_cut_of_edges_zero
  · intro j;simp [Matrix.vecMulVec_apply,ha]
  · intro j;simp [Matrix.vecMulVec_apply,hs]

theorem I5_jordan_active_binary_left_dim_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G:Finset I) (hG:Gᶜ.card=5)
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 0=0) (hs2:s 0=0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hIn:(inactiveLiteralLabels T G (unitVec 0)).card≤1):
    Module.finrank K ((labelSpan (K:=K) T.W (G\inactiveLiteralLabels T G (unitVec 0))).map jordanBinaryCut)=3:=by
  classical
  let J:=inactiveLiteralLabels T G (unitVec 0)
  let L:=(labelSpan (K:=K) T.W (G\J)).map jordanBinaryCut
  let Cs:=Matrix.vecMulVec a s
  let C0:=jordanBinaryCut Cs
  let E:=traceAnnihilator L
  have hC0:jordanBinaryLift C0=Cs:=by
    apply jordanBinaryLift_cut_of_edges_zero
    · intro p;simp [Cs,Matrix.vecMulVec_apply,ha2]
    · intro p;simp [Cs,Matrix.vecMulVec_apply,hs2]
  have hCs:Cs≠0:=by
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hs
    intro hz
    exact mul_ne_zero hp hq (congrFun (congrFun hz p) q)
  have hC: C0≠0:=fun hz=>hCs (by rw [←hC0,hz,map_zero])
  have hMem:C0∈E:=by
    apply (mem_traceAnnihilator_iff L C0).mpr
    have hle:L≤(tracePairLin C0).ker:=by
      dsimp [L,labelSpan]
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro M ⟨W,⟨i,rfl⟩,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [←jordanBinary_gamma_pair T C0 i.val,hC0]
      by_contra hn
      exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) (Finset.mem_sdiff.mp i.property).1
    intro M hM
    rw [tracePairLin_symm]
    exact hle hM
  have hdim:=finrank_traceAnnihilator L
  rw [Fintype.card_fin] at hdim
  have h1:1≤Module.finrank K E:=by
    have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem)
    rw [finrank_span_singleton hC] at hh
    exact hh
  have hle:E≤K∙C0:=by
    intro C hCmem
    have hH:(Gᶜ∪J).card≤6:=by have hh:=Finset.card_union_le Gᶜ J;change J.card≤1 at hIn;omega
    have hsup:∀ i∉Gᶜ∪J,T.gamma (jordanBinaryLift C) i=0:=by
      intro i hn
      have hg:i∈G:=by by_contra hz;exact hn (Finset.mem_union_left _ (Finset.mem_compl.mpr hz))
      have hj:i∉J:=fun hz=>hn (Finset.mem_union_right _ hz)
      rw [jordanBinary_gamma_pair]
      rw [tracePairLin_symm]
      exact (mem_traceAnnihilator_iff L C).mp hCmem _ ⟨T.W i,Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨hg,hj⟩⟩,rfl⟩,rfl⟩
    have hp:=station_supported_six_proportional h hi hAtoms a s ha hs h3 (Gᶜ∪J) hH
      (hsub.trans Finset.subset_union_left) (jordanBinaryLift C) hsup
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hp
    refine Submodule.mem_span_singleton.mpr ⟨c,jordanBinaryLift_injective ?_⟩
    rw [map_smul,hC0]
    exact hc
  have h2:Module.finrank K E≤1:=(Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hC])
  change Module.finrank K L=3
  change Module.finrank K L+Module.finrank K E=4 at hdim
  omega

#print axioms jordanBinary_gamma_pair
#print axioms I5_jordan_active_binary_left_dim_three
end M3Atoms
