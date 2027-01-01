import ProjectedNativeRowBank

/-! Native common-column families admit deletion of any independent
quotient pivot set in the first factor. The opposite bank retains
all physical rowpoints, giving the explicit two-mode surplus bound. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def commonColLin (a:Vec3 K):Vec3 K→ₗ[K]Mat3 K where
  toFun r:=dyad a r
  map_add' r s:=by ext i j;simp [dyad,Matrix.vecMulVec_apply,mul_add,Matrix.add_apply]
  map_smul' c r:=by ext i j;simp [dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def commonColSlice (a:Vec3 K) (R:Submodule K (Vec3 K)):Submodule K (Mat3 K):=R.map (commonColLin a)

theorem commonColSlice_outer_mem (a:Vec3 K) (R:Submodule K (Vec3 K)) (r:Vec3 K) (hr:r∈R):
    dyad a r∈commonColSlice a R:=⟨r,hr,rfl⟩

theorem commonColSlice_output (a:Vec3 K) (R:Submodule K (Vec3 K)) (C:Mat3 K)
    (hC:C∈commonColSlice a R) (B:Mat3 K):C*B∈pointBank a:=by
  obtain ⟨r,hr,rfl⟩:=hC
  change (dyad a r)*B∈pointBank a
  intro q
  refine Submodule.mem_span_singleton.mpr ⟨dotProduct r (B.col q),?_⟩
  funext p
  simp [dyad,Matrix.vecMulVec_apply,Matrix.col,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem point_projected_native_budget {T:TTape} (h:T.BrentExact)
    (G Z:Finset I) (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K))
    (hs:supported T G (commonColSlice a R))
    (hli:LinearIndependent K (fun i:{i // i∈Z}=>(pointBank (Q:=Fin 3) a).mkQ (T.U i))):
    Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z))+
      3*Module.finrank K R≤(G\Z).card:=by
  classical
  let E:=commonColSlice a R
  let H:=pointBank (Q:=Fin 3) a
  obtain ⟨L,hL⟩:=linear_interpolate hli (fun i:{i // i∈Z}=>T.U i.val)
  let F:Mat3 K→ₗ[K]Mat3 K:=LinearMap.id-L.comp H.mkQ
  have hfix:∀C∈E,∀B:Mat3 K,F (C*B)=C*B:=by
    intro C hC B
    change C*B-L (H.mkQ (C*B))=C*B
    have hq:H.mkQ (C*B)=0:=(Submodule.Quotient.mk_eq_zero H).mpr (commonColSlice_output a R C hC B)
    rw [hq,map_zero,sub_zero]
  have hkill:∀i∈Z,F (T.U i)=0:=by
    intro i hi
    change T.U i-L (H.mkQ (T.U i))=0
    rw [hL ⟨i,hi⟩,sub_self]
  exact projected_native_exterior_rank_budget h E G Z hs a ha R (fun r hr=>commonColSlice_outer_mem a R r hr) F hfix hkill

#print axioms commonColSlice_output
#print axioms point_projected_native_budget
end M3TwoTriangle
