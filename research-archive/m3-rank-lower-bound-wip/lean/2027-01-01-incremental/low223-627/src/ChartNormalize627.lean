import ChartWeights627
import ChartScaleNormalize730
/-! Exact scalar normalization of all 13 assigned slots; free factors only
absorb residual products at their genuine solo labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def freeU627:Finset (Fin 21):={6,7}
def freeV627:Finset (Fin 21):={8,9}
def freeW627:Finset (Fin 21):={10,11,12}

theorem free627_class (j:Fin 21):
    (j.val<6∧j∉freeU627∧j∉freeV627∧j∉freeW627)∨
    (j∈freeU627∧j∉freeV627∧j∉freeW627)∨
    (j∉freeU627∧j∈freeV627∧j∉freeW627)∨
    (j∉freeU627∧j∉freeV627∧j∈freeW627)∨
    (j∉knownU627∧j∉knownV627∧j∉knownW627∧j∉freeU627∧j∉freeV627∧j∉freeW627):=by
  fin_cases j <;> decide

structure ExactTable627 (T:Tape730 (K:=K)) where
  p : Params627 K
  exact : T.BrentExact
  stations : Station627 T
  U : ∀j∈knownU627,T.U j=Utable627 p j
  V : ∀j∈knownV627,T.V j=Vtable627 p j
  W : ∀j∈knownW627,T.W j=Wtable627 p j

theorem normalize_projective627 {T:Tape730 (K:=K)} (P:ProjectiveChart627 T):
    ∃T':Tape730 (K:=K),Nonempty (ExactTable627 T'):=by
  classical
  obtain ⟨x,hx,hX,hX'⟩:=complete_weights730 T.U (Utable627 P.p) knownU627 P.U
  obtain ⟨y,hy,hY,hY'⟩:=complete_weights730 T.V (Vtable627 P.p) knownV627 P.V
  obtain ⟨z,hz,hZ,hZ'⟩:=complete_weights730 T.W (Wtable627 P.p) knownW627 P.W
  let u:=fun j=>if j∈freeU627 then y j*z j else (x j)⁻¹
  let v:=fun j=>if j∈freeV627 then x j*z j else (y j)⁻¹
  let w:=fun j=>if j∈freeW627 then x j*y j else (z j)⁻¹
  have hu:∀j,u j≠0:=by intro j;dsimp [u];split_ifs <;> first | exact mul_ne_zero (hy j) (hz j) | exact inv_ne_zero (hx j)
  have hv:∀j,v j≠0:=by intro j;dsimp [v];split_ifs <;> first | exact mul_ne_zero (hx j) (hz j) | exact inv_ne_zero (hy j)
  have hw:∀j,w j≠0:=by intro j;dsimp [w];split_ifs <;> first | exact mul_ne_zero (hx j) (hy j) | exact inv_ne_zero (hz j)
  have hunit:∀j,u j*v j*w j=1:=by
    intro j
    rcases free627_class j with ⟨hj,hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU',hV',hW',hU,hV,hW⟩
    · have hknown:∀i:Fin 21,i.val<6→i∈knownU627∧i∈knownV627∧i∈knownW627:=by
        intro i;fin_cases i <;> decide
      obtain ⟨hxu,hyv,hzw⟩:=hknown j hj
      have hh:=chart_weight627 P j hj _ _ _ (hX _ hxu) (hY _ hyv) (hZ _ hzw)
      simp only [u,v,w,if_neg hU,if_neg hV,if_neg hW]
      calc
        (x j)⁻¹*(y j)⁻¹*(z j)⁻¹=(x j*y j*z j)⁻¹:=by
          field_simp [hx j,hy j,hz j] <;> ring
        _=1:=by rw [hh,inv_one]
    · simp only [u,v,w,if_pos hU,if_neg hV,if_neg hW];field_simp [hx j,hy j,hz j] <;> ring
    · simp only [u,v,w,if_neg hU,if_pos hV,if_neg hW];field_simp [hx j,hy j,hz j] <;> ring
    · simp only [u,v,w,if_neg hU,if_neg hV,if_pos hW];field_simp [hx j,hy j,hz j] <;> ring
    · simp [u,v,w,hU,hV,hW,hX' _ hU',hY' _ hV',hZ' _ hW']
  let T':=scaleTape T u v w
  refine ⟨T',⟨⟨P.p,scaleTape_exact P.exact u v w hunit,
    scaleTape_stations627 P.stations u v w hu hv hw,?_,?_,?_⟩⟩⟩
  · intro j hj
    have hg:∀i:Fin 21,i∈knownU627→i∉freeU627:=by intro i;fin_cases i <;> decide
    change u j•T.U j=_
    rw [hX j hj]
    simp only [u,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hx j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownV627→i∉freeV627:=by intro i;fin_cases i <;> decide
    change v j•T.V j=_
    rw [hY j hj]
    simp only [v,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hy j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownW627→i∉freeW627:=by intro i;fin_cases i <;> decide
    change w j•T.W j=_
    rw [hZ j hj]
    simp only [w,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hz j),one_smul]

theorem exact_chart627_exists {K:Type*} [Field K] [IsAlgClosed K] (R:Raw627 K):
    ∃T:Tape730 (K:=K),Nonempty (ExactTable627 T):=by
  obtain ⟨S,⟨A⟩⟩:=axisNormalized627_exists R
  obtain ⟨P⟩:=projective_chart627 A
  exact normalize_projective627 P

#print axioms normalize_projective627
#print axioms exact_chart627_exists
end M3Low627
