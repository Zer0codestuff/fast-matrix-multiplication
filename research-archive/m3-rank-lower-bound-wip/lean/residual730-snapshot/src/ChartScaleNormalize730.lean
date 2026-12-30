import ChartWeights730
import Chart730ZeroGeneral
/-! Remove every projective coefficient, preserving literal exactness
and the complete actual atom cover. Only the unheld coefficient at a
solo label absorbs its residual product. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem complete_weights730 (M N:Fin 21→Mat3 (K:=K)) (S:Finset (Fin 21))
    (h:∀j∈S,∃k:K,k≠0∧M j=k•N j):
    ∃v:Fin 21→K,(∀j,v j≠0)∧(∀j∈S,M j=v j•N j)∧(∀j∉S,v j=1):=by
  classical
  have hall:∀j:Fin 21,∃k:K,k≠0∧(j∈S→ M j=k•N j)∧(j∉S→k=1):=by
    intro j
    by_cases hj:j∈S
    · obtain ⟨k,hk,he⟩:=h j hj
      exact ⟨k,hk,fun _=>he,fun hh=>False.elim (hh hj)⟩
    · exact ⟨1,one_ne_zero,fun hh=>False.elim (hj hh),fun _=>rfl⟩
  choose v hnv hv hv' using hall
  exact ⟨v,hnv,hv,hv'⟩

def freeU730:Finset (Fin 21):={5,6}
def freeV730:Finset (Fin 21):={7,8}
def freeW730:Finset (Fin 21):={9,10,11,12}

theorem free730_class (j:Fin 21):
    (j.val<5∧j∉freeU730∧j∉freeV730∧j∉freeW730)∨
    (j∈freeU730∧j∉freeV730∧j∉freeW730)∨
    (j∉freeU730∧j∈freeV730∧j∉freeW730)∨
    (j∉freeU730∧j∉freeV730∧j∈freeW730)∨
    (j∉knownU730∧j∉knownV730∧j∉knownW730∧j∉freeU730∧j∉freeV730∧j∉freeW730):=by
  fin_cases j <;> decide

structure ExactTable730 (T:Tape730 (K:=K)) where
  p : Params730 K
  heps : p.eps=0∨p.eps=1
  hz : p.eps=0∨p.z≠1
  exact : T.BrentExact
  stations : Station730 T (b1_730 p.eps)
  U : ∀j∈knownU730,T.U j=Utable730 p j
  V : ∀j∈knownV730,T.V j=Vtable730 p j
  W : ∀j∈knownW730,T.W j=Wtable730 p j

theorem normalize_projective730 {T:Tape730 (K:=K)} (P:ProjectiveChart730 T):
    ∃T':Tape730 (K:=K),Nonempty (ExactTable730 T'):=by
  classical
  obtain ⟨x,hx,hX,hX'⟩:=complete_weights730 T.U (Utable730 P.p) knownU730 P.U
  obtain ⟨y,hy,hY,hY'⟩:=complete_weights730 T.V (Vtable730 P.p) knownV730 P.V
  obtain ⟨z,hz,hZ,hZ'⟩:=complete_weights730 T.W (Wtable730 P.p) knownW730 P.W
  let u:=fun j=>if j∈freeU730 then y j*z j else (x j)⁻¹
  let v:=fun j=>if j∈freeV730 then x j*z j else (y j)⁻¹
  let w:=fun j=>if j∈freeW730 then x j*y j else (z j)⁻¹
  have hu:∀j,u j≠0:=by intro j;dsimp [u];split_ifs <;> first | exact mul_ne_zero (hy j) (hz j) | exact inv_ne_zero (hx j)
  have hv:∀j,v j≠0:=by intro j;dsimp [v];split_ifs <;> first | exact mul_ne_zero (hx j) (hz j) | exact inv_ne_zero (hy j)
  have hw:∀j,w j≠0:=by intro j;dsimp [w];split_ifs <;> first | exact mul_ne_zero (hx j) (hy j) | exact inv_ne_zero (hz j)
  have hunit:∀j,u j*v j*w j=1:=by
    intro j
    rcases free730_class j with ⟨hj,hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU',hV',hW',hU,hV,hW⟩
    · have hknown:∀i:Fin 21,i.val<5→i∈knownU730∧i∈knownV730∧i∈knownW730:=by
        intro i;fin_cases i <;> decide
      obtain ⟨hxu,hyv,hzw⟩:=hknown j hj
      have hh:=chart_weight730 P j hj _ _ _ (hX _ hxu) (hY _ hyv) (hZ _ hzw)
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
  refine ⟨T',⟨⟨P.p,P.heps,P.hz,scaleTape_exact P.exact u v w hunit,
    scaleTape_stations730 P.stations u v w hu hv hw,?_,?_,?_⟩⟩⟩
  · intro j hj
    have hg:∀i:Fin 21,i∈knownU730→i∉freeU730:=by intro i;fin_cases i <;> decide
    change u j•T.U j=_
    rw [hX j hj]
    simp only [u,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hx j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownV730→i∉freeV730:=by intro i;fin_cases i <;> decide
    change v j•T.V j=_
    rw [hY j hj]
    simp only [v,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hy j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownW730→i∉freeW730:=by intro i;fin_cases i <;> decide
    change w j•T.W j=_
    rw [hZ j hj]
    simp only [w,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hz j),one_smul]

theorem exact_table730_chart0 {T:Tape730 (K:=K)} (P:ExactTable730 T) (he:P.p.eps=0):
    Nonempty (Chart730ZeroGeneral T):=by
  classical
  refine ⟨⟨P.p.a,P.p.b,P.p.c,P.p.d,P.p.z,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [b1_730,vec0,he] using P.stations
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 0 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 1 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 2 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 3 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 4 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 7 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 8 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 9 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 10 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 11 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 12 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 0 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 1 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 2 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 3 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 4 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 5 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 6 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 9 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 10 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 11 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 12 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 0 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 1 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 2 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 3 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 4 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 5 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 6 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 7 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 8 (by decide)

theorem exact_table730_chart1 {T:Tape730 (K:=K)} (P:ExactTable730 T) (he:P.p.eps=1):
    Nonempty (Chart730One T):=by
  classical
  have hn:P.p.z≠1:=P.hz.resolve_left (by rw [he];exact one_ne_zero)
  refine ⟨⟨P.p.a,P.p.b,P.p.c,P.p.d,P.p.z,hn,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [b1_730,vec0,he] using P.stations
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 0 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 1 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 2 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 3 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 4 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 7 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 8 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 9 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 10 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 11 (by decide)
  · simpa [Utable730,u9_730,he,b0_730,b1_730,vec0] using P.U 12 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 0 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 1 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 2 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 3 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 4 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 5 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 6 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 9 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 10 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 11 (by decide)
  · simpa [Vtable730,v3_730,v9_730,he,vec0,neg_zero] using P.V 12 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 0 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 1 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 2 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 3 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 4 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 5 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 6 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 7 (by decide)
  · simpa [Wtable730,p0_730,p1_730] using P.W 8 (by decide)

theorem raw730_normalized_charts [IsAlgClosed K] (R:Raw730 K):
    ∃T:Tape730 (K:=K),T.BrentExact∧(Nonempty (Chart730ZeroGeneral T)∨Nonempty (Chart730One T)):=by
  obtain ⟨T,⟨D⟩⟩:=axisNormalized730_exists R
  obtain ⟨P⟩:=projective_chart730 D
  obtain ⟨T',⟨Q⟩⟩:=normalize_projective730 P
  refine ⟨T',Q.exact,?_⟩
  rcases Q.heps with he|he
  · exact Or.inl (exact_table730_chart0 Q he)
  · exact Or.inr (exact_table730_chart1 Q he)

#print axioms complete_weights730
#print axioms normalize_projective730
#print axioms exact_table730_chart0
#print axioms exact_table730_chart1
#print axioms raw730_normalized_charts
end M3Low223
