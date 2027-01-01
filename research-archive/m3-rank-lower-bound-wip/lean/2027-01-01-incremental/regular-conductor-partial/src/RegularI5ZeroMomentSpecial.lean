import RegularI5ThinEight
import RegularSemiPartialPoint
/-! A zero single old lift is in the distinguished special rowline.
This uses all first-conductor words, exact disjoint native products,
reciprocity and the full physical symmetric block. No Hessian
nondegeneracy or chosen nonstationary conductor word is needed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_zero_old_moment_special
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (theta u v:Fin 3→K) (hTheta:theta≠0) (hu:u≠0) (hu2:u 2=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0)
    (hOld:∀ i∈G,T.maskLin eta u i*T.alpha (Matrix.vecMulVec theta v) i=0):
    v∈K∙unitVec 2:=by
  classical
  let Z:=G.filter (fun i=>T.maskLin eta u i=0)
  let A:=Matrix.vecMulVec theta v
  have hAS(i:I)(hi:i∉Z):T.alpha A i=0:=by
    by_cases hI:i∈G
    · have hU:T.maskLin eta u i≠0:=fun he=>hi (Finset.mem_filter.mpr ⟨hI,he⟩)
      exact (mul_eq_zero.mp (hOld i hI)).resolve_left hU
    · exact hA i hI
  have hRow(d:T.conductorD eta):Matrix.vecMul v (h.firstRepLin eta d u)=0:=by
    have hC(i:I)(hi:i∈Z):T.gamma (h.firstRepLin eta d u) i=0:=by
      rw [h.gamma_firstRepLin eta d u i]
      rw [(Finset.mem_filter.mp hi).2,zero_mul]
    have hh:=alpha_gamma_disjoint_zero_product h Z A (h.firstRepLin eta d u) hAS hC
    rw [show A=Matrix.vecMulVec theta v from rfl,Matrix.vecMulVec_mul] at hh
    exact outer_left_injective theta hTheta (by simpa using hh)
  have hSym(C:Matrix (Fin 3) (Fin 3) K)(hC:C∈T.physicalE eta):C.transpose=C:=by
    have hh:=regularSemi_joint_coordinates C (c.joint_symmetry heta hC)
    ext i j
    fin_cases i <;>fin_cases j <;>simp [Matrix.transpose_apply,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2]
  let F:= (dotLin u).comp (leftApply (Q:=Fin 3) v)
  have hKer:T.physicalE eta≤F.ker:=by
    apply physicalE_le_of_firstRep_mem h eta
    intro d w
    have hRec(x y:Fin 3→K):Matrix.vecMul x (h.firstRepLin eta d y)=Matrix.vecMul y (h.firstRepLin eta d x):=
      h.conductor_reciprocity eta heta d.val (h.firstRepLin eta d) (h.gamma_firstRepLin eta d) y x
    have h0:Matrix.vecMul u (h.firstRepLin eta d v)=0:=(hRec u v).trans (hRow d)
    have h1:(h.firstRepLin eta d v).mulVec u=0:=by
      rw [←Matrix.mulVec_transpose,hSym _ (firstRep_mem_physicalE h eta d v)] at h0
      exact h0
    apply LinearMap.mem_ker.mpr
    change dotProduct u (leftApply (Q:=Fin 3) v (h.firstRepLin eta d w))=0
    rw [leftApply_eq_vecMul]
    rw [dotProduct_comm,hRec v w,←Matrix.dotProduct_mulVec,h1,dotProduct_zero]
  let k:=unitVec (K:=K) 2
  let p:=v-v 2•k
  have hp2:p 2=0:=by simp [p,k,unitVec,Pi.smul_apply,Pi.sub_apply]
  by_contra hn
  have hp0:p≠0:=by
    intro hz
    exact hn (Submodule.mem_span_singleton.mpr ⟨v 2,(sub_eq_zero.mp hz).symm⟩)
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hu
  have hj2:j≠2:=fun h=>hj (h.symm ▸ hu2)
  have hjZ:unitVec (K:=K) j 2=0:=by simp [unitVec,Pi.single_apply,Ne.symm hj2]
  obtain ⟨C,hC,hpC⟩:=semi_bank_row_surjective p (unitVec j) hp0 hp2 hjZ
  have hCE:C∈T.physicalE eta:=(c.semi_full_physical_bank heta he).symm ▸ hC
  have hAz:dotProduct u (Matrix.vecMul v C)=0:=by
    have hh:=LinearMap.mem_ker.mp (hKer hCE)
    change dotProduct u (leftApply (Q:=Fin 3) v C)=0 at hh
    rwa [leftApply_eq_vecMul] at hh
  have hEdge:=regularSemi_joint_coordinates C hC
  have hK0:dotProduct (Matrix.vecMul k C) u=0:=by
    simp [k,unitVec,Matrix.single_one_vecMul,Matrix.row_apply,dotProduct,Fin.sum_univ_three,hEdge.2.2.1,hEdge.2.2.2.1,hu2]
  have hv:v=p+v 2•k:=by dsimp [p];abel
  rw [hv,Matrix.add_vecMul,Matrix.smul_vecMul,hpC,dotProduct_comm,add_dotProduct,smul_dotProduct,hK0,smul_zero,add_zero] at hAz
  exact hj (by simpa [unitVec,single_dotProduct] using hAz)

#print axioms RegularResponseRows.semi_zero_old_moment_special
end M3Atoms
