import ActualConductorDyadData
import AffineGroupData
import ConicWords

/-! In the zero-station critical d=3,e=5 conductor, all literal
active first factors low implies at least eight projective groups:
five/six by actual finite selectors, seven by affine Hankel moments. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I] [Nonempty Q]

theorem allLow_zeroStation_group_ge_eight
    {T:MatrixTape K (Fin 3) Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (eta:Q→K) (heta:eta≠0) (u0:Fin 3→K)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→
      ∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p) :
    8≤(projectiveGroups (fun i=>Matrix.vecMulVec ((T.U i).mulVec eta)
      (conductorCoordinates T eta hd i))).card := by
  classical
  by_contra hb
  let a:=fun i=>(T.U i).mulVec eta
  let d:=conductorCoordinates T eta hd
  let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (d i))).card
  change ¬8≤n at hb
  by_cases hs:n≤6
  · exact no_zero_station_finite_conductor hm (by decide) hq hpoint eta heta u0 hn hgen hne hM hd he hpt hmeet hnone hs
  · obtain ⟨hz,he'⟩:=actual_zeroStation_dyad_data hm hq eta heta u0 hn hM hd he hpt hmeet hnone
    obtain ⟨A,B,t,g,k,ht,hact,hdyad⟩:=affine_group_data_of_many a d hz he' (by omega)
    have hrow (i:I) (hi:k i≠0) : ∃ b:Q→K,T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) b := by
      have ha0:affineQuad (t (g i))≠0 := by
        intro h
        have h0:=congrFun h 0
        simpa [affineQuad] using h0
      have hA0:A (affineQuad (t (g i)))≠0 := fun h=>ha0 (A.injective (h.trans (map_zero A).symm))
      have hB0:B (binaryQuadratic 1 (t (g i)))≠0 := by
        intro h
        apply ha0
        rw [←binaryQuadratic_affine_eq]
        exact B.injective (h.trans (map_zero B).symm)
      have hd0:d i≠0 := by
        intro h
        have hrec:=hdyad i
        rw [h] at hrec
        simp only [Matrix.vecMulVec_zero] at hrec
        have hnon:=rankone_dyad_ne_zero (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))
          (by simpa only [binaryQuadratic_affine_eq] using hA0) hB0
        exact (smul_ne_zero hi hnon) hrec.symm
      obtain ⟨p,hp,hU⟩:=hLow i hd0
      have hdya:=hdyad i
      rw [binaryQuadratic_affine_eq] at hdya
      obtain ⟨c,hc,hcA⟩:=dyad_equal_implies_first_proportional (a i) (A (affineQuad (t (g i))))
        (d i) (B (binaryQuadratic 1 (t (g i)))) (hne i) hd0 (k i) (by
          simpa only [binaryQuadratic_affine_eq] using hdyad i)
      have hAin: A (affineQuad (t (g i)))∈K∙p := by
        have hmem:=mulVec_mem_pointBank (T.U i) p hU eta
        change a i∈K∙p at hmem
        rw [hcA] at hmem
        have hh: c⁻¹ • (c • A (affineQuad (t (g i))))∈K∙p :=
          (K∙p).smul_mem _ hmem
        simpa [smul_smul,inv_mul_cancel₀ hc] using hh
      have heq:K∙A (affineQuad (t (g i)))=K∙p := by
        apply Submodule.eq_of_le_of_finrank_le
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hAin
        · rw [finrank_span_singleton hA0,finrank_span_singleton hp]
      have hU' : T.U i∈pointBank (A (affineQuad (t (g i)))) := by
        change T.U i∈columnBank (K∙A (affineQuad (t (g i))))
        rwa [heq]
      have hx (q:Q):∃ b:K,b • A (affineQuad (t (g i)))=fun p=>T.U i p q :=
        Submodule.mem_span_singleton.mp (hU' q)
      choose b hb using hx
      refine ⟨b,?_⟩
      ext p q
      simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using (congrFun (hb q) p).symm
    let b:I→Q→K:=fun i=>if hi:k i≠0 then Classical.choose (hrow i hi) else 0
    have hU (i:I) (hi:k i≠0):T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i) := by
      change T.U i=Matrix.vecMulVec _ (if hi':k i≠0 then Classical.choose (hrow i hi') else 0)
      rw [dif_pos hi]
      exact Classical.choose_spec (hrow i hi)
    have hword:=affine_conicWords_realized T a d (actual_conductor_coordinate_words T eta hd) g k t A B hdyad
    obtain ⟨G,hG⟩:=small_allLow_conic_atom T hm hq hpoint g k t b A ht (by omega) (by omega) hact hU hword
    exact hnone G hG

#print axioms allLow_zeroStation_group_ge_eight
end M3Integration
