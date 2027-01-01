import HinvResponseNormal
import HinvDetDistinctTerminal

/-! Complete elementary geometry of the invertible-Hankel sextic
normal, with a nonzero response determinant quadratic relation.
The plane, reducible, distinct-cubic, smooth and cone alternatives
are derived, not supplied as additional substantive premises. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem hinv_quadric_geometry_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k) (hU:SexticUniqueKernelData M k)
    (hQ:∃y:Fin 4→F,(R y).det≠0)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0)
    (hA:∀y:Fin 4→F,y≠0→(R y).det=0→(M y).det=0→(M y).adjugate≠0):False := by
  let Q: MvPolynomial (Fin 4) F:=(linearMatrixPolynomial R).det
  let D: MvPolynomial (Fin 4) F:=(linearMatrixPolynomial M).det
  have hEvalQ(y:Fin 4→F):eval y Q=(R y).det:=by
    change eval y (linearMatrixPolynomial R).det=_
    rw [RingHom.map_det]
    rw [show (eval y).mapMatrix (linearMatrixPolynomial R)=(linearMatrixPolynomial R).map (eval y) from rfl,linearMatrixPolynomial_eval]
  have hEvalD(y:Fin 4→F):eval y D=(M y).det:=by
    change eval y (linearMatrixPolynomial M).det=_
    rw [RingHom.map_det]
    rw [show (eval y).mapMatrix (linearMatrixPolynomial M)=(linearMatrixPolynomial M).map (eval y) from rfl,linearMatrixPolynomial_eval]
  have hQ0:Q≠0:=by
    obtain ⟨y,hy⟩:=hQ
    intro hz
    exact hy (by rw [←hEvalQ,hz,map_zero])
  have hQHom:Q.IsHomogeneous 2:=matrixPolynomial_det_two_homogeneous _ (linearMatrixPolynomial_homogeneous R)
  have hQzero:aeval k Q=0:=by
    apply MvPolynomial.funext
    intro x
    rw [eval_comp_substitution,map_zero,hEvalQ,hzero]
  have hA':∀y:Fin 4→F,y≠0→eval y Q=0→(M y).det=0→(M y).adjugate≠0:=
    fun y hy hz hd=>hA y hy ((hEvalQ y).symm.trans hz) hd
  by_cases hp:Prime Q
  · by_cases hdiv:Q∣D
    · obtain ⟨G,hG⟩:=hdiv
      have hSing(y:Fin 4→F)(hy:(R y).det=0):(M y).det=0:=by
        rw [←hEvalD,hG,map_mul,hEvalQ,hy,zero_mul]
      have hRank:Module.finrank F R.range≤4:=by
        have hh:=Submodule.finrank_le R.range
        simpa [Module.finrank_matrix] using hh
      by_cases hsmall:Module.finrank F R.range≤2
      · exact hinv_response_image_le_two_impossible M R k hk hbase hK hQ hzero hA hsmall
      · have hr:Module.finrank F R.range=3∨Module.finrank F R.range=4:=by omega
        rcases hr with h3|h4
        · obtain ⟨N,hN,hTrace⟩:=trace_normal_two_response R h3
          by_cases hdet:N.det=0
          · obtain ⟨L,L',hFac⟩:=rank_one_trace_normal_split R N hN hdet hTrace
            exact hinv_split_response_impossible M R k hk hbase hK hQ hzero hA L L' hFac
          · obtain ⟨A,hGauge⟩:=trace_zero_response_cone_gauge R h3 N hdet hTrace
            exact hinv_standard_response_cone M R k hk hbase hK hzero hSing hA A hGauge
        · obtain ⟨A,hGauge⟩:=full_response_segre_gauge R h4
          exact hinv_standard_response_segre M R k hk hbase hK hU hzero hSing hA A hGauge
    · have hD0:D≠0:=by intro hz;apply hdiv;rw [hz];exact dvd_zero _
      have hqa:aeval (affineCurve k) Q=0:=by simp [affineCurve_substitution,hQzero,binaryAffine]
      exact hinv_quadric_distinct_det_impossible M k hk hK Q hp hQHom hqa hD0 hdiv (sextic_det_pullback_zero M k hK)
  · exact hinv_reducible_quadric_impossible M k hk hbase hK Q hQ0 hQHom hQzero hp hA'

set_option pp.fullNames true
#print axioms hinv_quadric_geometry_impossible
end M3Integration
