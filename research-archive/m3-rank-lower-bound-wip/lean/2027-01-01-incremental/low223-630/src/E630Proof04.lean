import E630Proof03
import ChartWeights730
import ChartScaleNormalize730
import ExactPlaneEight
import ProjectedPairForbidden730


/- Exact body of ChartWeights630.lean; imports hoisted. -/
/-! Six doubly or triply assigned labels have native product coefficient one. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem chart_weight630 {T:Tape730 (K:=K)} (P:ProjectiveChart630 T)
    (j:Fin 21) (hj:j.val<6) (x y z:K)
    (hX:T.U j=x•Utable630 P.p j) (hY:T.V j=y•Vtable630 P.p j)
    (hZ:T.W j=z•Wtable630 P.p j):x*y*z=1:=by
  classical
  have hj':j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 0 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 1 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec2 vec0 frame_vec2_ne730 frame_vec0_ne730
      (by rw [P.stations.C2];decide) 2 (by rw [P.stations.C2];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 3 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 4 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec2 vec0 frame_vec2_ne730 frame_vec0_ne730
      (by rw [P.stations.C2];decide) 5 (by rw [P.stations.C2];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable630,Vtable630,Wtable630,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_630,p1_630] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem scaleTape_stations630 {T:Tape730 (K:=K)}
    (S:Station630 T) (u v w:Fin 21→K)
    (hu:∀i,u i≠0) (hv:∀i,v i≠0) (hw:∀i,w i≠0):Station630 (scaleTape T u v w):=by
  have hA(C:M3Low223.Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate C=activeSlice T.rotate C:=
    scaleTape_support730 T.rotate v w u hu C
  have hB(C:M3Low223.Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate.rotate C=activeSlice T.rotate.rotate C:=
    scaleTape_support730 T.rotate.rotate w u v hv C
  have hC:=scaleTape_support730 T u v w hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hA];exact S.A0
  · rw [hA];exact S.A1
  · rw [hB];exact S.B0
  · rw [hB];exact S.B1
  · rw [hC];exact S.C0
  · rw [hC];exact S.C1
  · rw [hC];exact S.C2
  · intro H hh
    exact S.allA H (scaleTape_Aatom_old _ _ _ _ hu _ hh)
  · intro H hh
    exact S.allB H (scaleTape_Batom_old _ _ _ _ hv _ hh)
  · intro H hh
    rcases hh with ⟨h3,a,r,ha,hr,h⟩
    exact S.allC H ⟨h3,a,r,ha,hr,(hC _).symm.trans h⟩


#print axioms chart_weight630
#print axioms scaleTape_stations630
end M3Low630

/- Exact body of ChartNormalize630.lean; imports hoisted. -/
/-! Exact scalar normalization of all 13 assigned slots; free factors only
absorb residual products at their genuine solo labels. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def freeU630:Finset (Fin 21):={6,7}
def freeV630:Finset (Fin 21):={8,9}
def freeW630:Finset (Fin 21):={10,11,12}

theorem free630_class (j:Fin 21):
    (j.val<6∧j∉freeU630∧j∉freeV630∧j∉freeW630)∨
    (j∈freeU630∧j∉freeV630∧j∉freeW630)∨
    (j∉freeU630∧j∈freeV630∧j∉freeW630)∨
    (j∉freeU630∧j∉freeV630∧j∈freeW630)∨
    (j∉knownU630∧j∉knownV630∧j∉knownW630∧j∉freeU630∧j∉freeV630∧j∉freeW630):=by
  fin_cases j <;> decide

structure ExactTable630 (T:Tape730 (K:=K)) where
  p : Params630 K
  exact : T.BrentExact
  stations : Station630 T
  U : ∀j∈knownU630,T.U j=Utable630 p j
  V : ∀j∈knownV630,T.V j=Vtable630 p j
  W : ∀j∈knownW630,T.W j=Wtable630 p j

theorem normalize_projective630 {T:Tape730 (K:=K)} (P:ProjectiveChart630 T):
    ∃T':Tape730 (K:=K),Nonempty (ExactTable630 T'):=by
  classical
  obtain ⟨x,hx,hX,hX'⟩:=complete_weights730 T.U (Utable630 P.p) knownU630 P.U
  obtain ⟨y,hy,hY,hY'⟩:=complete_weights730 T.V (Vtable630 P.p) knownV630 P.V
  obtain ⟨z,hz,hZ,hZ'⟩:=complete_weights730 T.W (Wtable630 P.p) knownW630 P.W
  let u:=fun j=>if j∈freeU630 then y j*z j else (x j)⁻¹
  let v:=fun j=>if j∈freeV630 then x j*z j else (y j)⁻¹
  let w:=fun j=>if j∈freeW630 then x j*y j else (z j)⁻¹
  have hu:∀j,u j≠0:=by intro j;dsimp [u];split_ifs <;> first | exact mul_ne_zero (hy j) (hz j) | exact inv_ne_zero (hx j)
  have hv:∀j,v j≠0:=by intro j;dsimp [v];split_ifs <;> first | exact mul_ne_zero (hx j) (hz j) | exact inv_ne_zero (hy j)
  have hw:∀j,w j≠0:=by intro j;dsimp [w];split_ifs <;> first | exact mul_ne_zero (hx j) (hy j) | exact inv_ne_zero (hz j)
  have hunit:∀j,u j*v j*w j=1:=by
    intro j
    rcases free630_class j with ⟨hj,hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU,hV,hW⟩|⟨hU',hV',hW',hU,hV,hW⟩
    · have hknown:∀i:Fin 21,i.val<6→i∈knownU630∧i∈knownV630∧i∈knownW630:=by
        intro i;fin_cases i <;> decide
      obtain ⟨hxu,hyv,hzw⟩:=hknown j hj
      have hh:=chart_weight630 P j hj _ _ _ (hX _ hxu) (hY _ hyv) (hZ _ hzw)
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
    scaleTape_stations630 P.stations u v w hu hv hw,?_,?_,?_⟩⟩⟩
  · intro j hj
    have hg:∀i:Fin 21,i∈knownU630→i∉freeU630:=by intro i;fin_cases i <;> decide
    change u j•T.U j=_
    rw [hX j hj]
    simp only [u,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hx j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownV630→i∉freeV630:=by intro i;fin_cases i <;> decide
    change v j•T.V j=_
    rw [hY j hj]
    simp only [v,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hy j),one_smul]
  · intro j hj
    have hg:∀i:Fin 21,i∈knownW630→i∉freeW630:=by intro i;fin_cases i <;> decide
    change w j•T.W j=_
    rw [hZ j hj]
    simp only [w,if_neg (hg _ hj),smul_smul,inv_mul_cancel₀ (hz j),one_smul]

theorem exact_chart630_exists {K:Type*} [Field K] [IsAlgClosed K] (R:Raw630 K):
    ∃T:Tape730 (K:=K),Nonempty (ExactTable630 T):=by
  obtain ⟨S,⟨A⟩⟩:=axisNormalized630_exists R
  obtain ⟨P⟩:=projective_chart630 A
  exact normalize_projective630 P

#print axioms normalize_projective630
#print axioms exact_chart630_exists
end M3Low630

/- Exact body of ChartUnits630.lean; imports hoisted. -/
/-! All unit guards are derived from filled physical pointbanks, not
assumptions on the raw chart parameters. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem filled_point_extra630 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a:Vec3 K) (ha:a≠0) (G:Finset (Fin 21)) (h3:G.card=3)
    (hbank:∀j∈G,T.U j∈pointBank a) (i:Fin 21) (hi:i∉G)
    (hUi:T.U i∈pointBank a):False:=by
  have hc:=exact_point_capacity3 h (by simp) a ha (insert i G) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hUi
    · exact hbank j hj)
  rw [Finset.card_insert_of_notMem hi,h3] at hc
  omega

theorem chart_z1_ne630 {T:Tape730 (K:=K)} (C:ExactTable630 T):C.p.z1≠0:=by
  intro hz
  have hbank:=rankOne_support3_bank C.exact.rotate.rotate vec0 vec1 frame_vec0_ne730
    frame_vec1_ne730 (by simp) (by rw [C.stations.B0];decide)
  rw [C.stations.B0] at hbank
  apply filled_point_extra630 C.exact.rotate.rotate vec0 frame_vec0_ne730 B0set630 (by decide)
    (fun j hj=>by rw [←hbank];exact activeU_mem T.rotate.rotate _ _ hj) 5 (by decide)
  change T.W 5∈pointBank vec0
  rw [C.W 5 (by decide)]
  change Matrix.vecMulVec (![1,0,-C.p.z1]:Vec3 K) p0_630∈pointBank vec0
  rw [hz,neg_zero]
  exact pointBank_outer730 _ _

theorem chart_z5_ne630 {T:Tape730 (K:=K)} (C:ExactTable630 T):C.p.z5≠0:=by
  intro hz
  have hbank:=rankOne_support3_bank C.exact.rotate vec0 ![0,1,1] frame_vec0_ne730
    p0_ne630 (by simp) (by rw [C.stations.A0];decide)
  rw [C.stations.A0] at hbank
  apply filled_point_extra630 C.exact.rotate vec0 frame_vec0_ne730 A0set630 (by decide)
    (fun j hj=>by rw [←hbank];exact activeU_mem T.rotate _ _ hj) 3 (by decide)
  change T.V 3∈pointBank vec0
  rw [C.V 3 (by decide)]
  change Matrix.vecMulVec (![1,0,-C.p.z5]:Vec3 K) vecJ∈pointBank vec0
  rw [hz,neg_zero]
  exact pointBank_outer730 _ _

theorem chart_z6_ne630 {T:Tape730 (K:=K)} (C:ExactTable630 T):C.p.z6≠0:=by
  intro hz
  have hbank (j:Fin 21) (hj:j∈B0set630):(T.U j).transpose∈pointBank vec1:=by
    exact rankOne_support3_transpose_bank C.exact.rotate.rotate vec0 vec1 frame_vec0_ne730
      frame_vec1_ne730 (by simp) (by rw [C.stations.B0];decide) j (C.stations.B0.symm▸hj)
  apply filled_point_extra630 C.exact.reverse.rotate.rotate vec1 frame_vec1_ne730 B0set630 (by decide)
    (fun j hj=>hbank j hj) 4 (by decide)
  change (T.U 4).transpose∈pointBank vec1
  rw [C.U 4 (by decide)]
  change (Matrix.vecMulVec vec1 (![0,1,-C.p.z6]:Vec3 K)).transpose∈pointBank vec1
  rw [hz,neg_zero]
  have he:(Matrix.vecMulVec vec1 (![0,1,0]:Vec3 K)).transpose=Matrix.vecMulVec vec1 vec1:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,vec1]
  rw [he]
  exact pointBank_outer730 _ _

#print axioms chart_z1_ne630
#print axioms chart_z5_ne630
#print axioms chart_z6_ne630
end M3Low630
