import ReciprocalShears

/-! Extract the inner row and column of each literal support-three
station. Opposite products vanish exactly; diagonal products are
nonzero by the native reciprocal identity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

structure ReciprocalTriple (L R:Fin 3→Mat3 K) (a r:Vec3 K) where
  row:Fin 3→Vec3 K
  col:Fin 3→Vec3 K
  left_eq:∀i,L i=dyad a (row i)
  right_eq:∀i,R i=dyad (col i) r
  off:∀i j,i≠j→dotProduct (row i) (col j)=0
  diag:∀i,dotProduct (row i) (col i)≠0

noncomputable def ReciprocalTriple.ofProducts (L R:Fin 3→Mat3 K) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (hL:∀i,∃b:Vec3 K,L i=dyad a b) (hR:∀i,∃d:Vec3 K,R i=dyad d r)
    (hcross:∀i j,i≠j→L i*R j=0) (hdiag:∀i,∃t:K,t • (L i*R i)=dyad a r):
    ReciprocalTriple L R a r:=by
  choose b hb using hL
  choose d hd using hR
  refine ⟨b,d,hb,hd,?_,?_⟩
  · intro i j hne
    apply dyad_cross_dot_zero _ _ _ _ ha hr
    rw [←hb,←hd]
    exact hcross i j hne
  · intro i hz
    obtain ⟨t,ht⟩:=hdiag i
    rw [hb,hd,dyad_mul,hz,zero_smul,smul_zero] at ht
    exact dyad_ne_zero a r ha hr ht.symm

theorem dyad_row_sameRay (a b r:Vec3 K) (ha:a≠0) (hb:b≠0)
    (h:∃d:Vec3 K,dyad a b=dyad d r):sameRay b r:=by
  obtain ⟨d,hd⟩:=h
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
  change a i≠0 at hi
  have he:∀j,a i*b j=d i*r j:=fun j=>congrFun (congrFun hd i) j
  let c:=d i/a i
  have hb':b=c • r:=by
    funext j
    change b j=c*r j
    apply mul_left_cancel₀ hi
    rw [he];dsimp [c];field_simp [hi] <;>ring
  refine ⟨c,?_,hb'⟩
  intro hc;apply hb;rw [hb',hc,zero_smul]

theorem dyad_col_sameRay (a b r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h:∃d:Vec3 K,dyad a r=dyad b d):sameRay a b:=by
  obtain ⟨d,hd⟩:=h
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hr
  change r j≠0 at hj
  have he:∀i,a i*r j=b i*d j:=fun i=>congrFun (congrFun hd i) j
  let c:=d j/r j
  have ha':a=c • b:=by
    funext i
    change a i=c*b i
    apply mul_right_cancel₀ hj
    rw [he];dsimp [c];field_simp [hj] <;>ring
  refine ⟨c,?_,ha'⟩
  intro hc;apply ha;rw [ha',hc,zero_smul]

theorem ReciprocalTriple.row_nonzero {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (i:Fin 3):Z.row i≠0:=by
  intro hz;apply Z.diag i;simp [hz]
theorem ReciprocalTriple.col_nonzero {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (i:Fin 3):Z.col i≠0:=by
  intro hz;apply Z.diag i;simp [hz]

theorem ReciprocalTriple.rowRay {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (ha:a≠0) (i:Fin 3) (b:Vec3 K)
    (h:∃d:Vec3 K,L i=dyad d b):sameRay (Z.row i) b:=
  dyad_row_sameRay a (Z.row i) b ha (Z.row_nonzero i) (by rwa [←Z.left_eq])

theorem ReciprocalTriple.colRay {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (hr:r≠0) (i:Fin 3) (b:Vec3 K)
    (h:∃d:Vec3 K,R i=dyad b d):sameRay (Z.col i) b:=
  dyad_col_sameRay (Z.col i) b r (Z.col_nonzero i) hr (by rwa [←Z.right_eq])

end M3TwoTriangle
