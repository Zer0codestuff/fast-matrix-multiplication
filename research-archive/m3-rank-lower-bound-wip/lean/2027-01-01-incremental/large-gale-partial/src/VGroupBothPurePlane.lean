import VGroupMixedTerminal

/-! X=0 dimension-three extremal group fills exactly the (Y,K,Z)
coordinate hyperplane and therefore includes the pure-Z test. This
is not an extra genericity hypothesis or assumption of a literal
matching residual coefficient. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}

def zeroXEmbed:(Fin 3→K)→ₗ[K](Fin 4→K) where
  toFun z:=![0,z 0,z 1,z 2]
  map_add' x y:=by funext i;fin_cases i <;>simp [Pi.add_apply]
  map_smul' c x:=by funext i;fin_cases i <;>simp [Pi.smul_apply]

theorem zeroXEmbed_inj:Function.Injective (zeroXEmbed (K:=K)):=by
  intro x y he
  funext i
  fin_cases i
  · exact congrFun he (1:Fin 4)
  · exact congrFun he (2:Fin 4)
  · exact congrFun he (3:Fin 4)

def zeroXPlane (θ η:Fin 2→K):Submodule K (Mat3 K):=((planeMatrixLin θ η).comp zeroXEmbed).range

theorem zeroXPlane_rank (θ η:Fin 2→K) (hθ:θ≠0) (hη:η≠0):Module.finrank K (zeroXPlane θ η)=3:=by
  have hi:Function.Injective ((planeMatrixLin θ η).comp (zeroXEmbed (K:=K))):=by
    intro x y he
    apply zeroXEmbed_inj
    apply planeMatrixLin_injective θ η hθ hη
    exact he
  rw [zeroXPlane,LinearMap.finrank_range_of_inj hi,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem zeroXPlane_mem (θ η:Fin 2→K) (z:Fin 4→K) (hz:z 0=0):planeMatrix θ η z∈zeroXPlane θ η:=by
  refine ⟨![z 1,z 2,z 3],?_⟩
  change planeMatrix θ η (zeroXEmbed ![z 1,z 2,z 3])=planeMatrix θ η z
  have he:zeroXEmbed ![z 1,z 2,z 3]=z:=by
    funext i;fin_cases i
    · exact hz.symm
    · rfl
    · rfl
    · rfl
  rw [he]

theorem groupPlane_left_zero (θ η:Fin 2→K) (B:Mat3 K) (h:B∈groupDoublePlane θ η)
    (p:Vec3 K) (hp₀:dotProduct p (![0,1,0]:Vec3 K)=0)
    (hpt:dotProduct p ![θ 0,0,θ 1]=0):leftApply p B=0:=by
  rw [leftApply_eq_vecMul]
  funext j
  change dotProduct p (B.col j)=(0:Vec3 K) j
  rw [Pi.zero_apply]
  obtain ⟨a,b,he⟩:=Submodule.mem_span_pair.mp (h.1 j)
  change a • (![0,1,0]:Vec3 K)+b•![θ 0,0,θ 1]=B.col j at he
  rw [←he,dotProduct_add,dotProduct_smul,dotProduct_smul,hp₀,hpt]
  simp

theorem groupPlane_right_zero (θ η:Fin 2→K) (B:Mat3 K) (h:B∈groupDoublePlane θ η)
    (r:Vec3 K) (hr₀:dotProduct r (![1,1,0]:Vec3 K)=0)
    (hrr:dotProduct r ![0,-η 0,η 1]=0):leftApply r B.transpose=0:=by
  rw [leftApply_eq_vecMul]
  funext j
  change dotProduct r (B.row j)=(0:Vec3 K) j
  rw [Pi.zero_apply]
  obtain ⟨a,b,he⟩:=Submodule.mem_span_pair.mp (h.2 j)
  change a • (![1,1,0]:Vec3 K)+b•![0,-η 0,η 1]=B.row j at he
  rw [←he,dotProduct_add,dotProduct_smul,dotProduct_smul,hr₀,hrr]
  simp

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem physical_range_eq_Xzero (hJ:J.card=4) (hx:∀x:G.E,G.physical x 1 0=0):
    G.physical.range=zeroXPlane G.θ G.η:=by
  have hn:J.Nonempty:=Finset.card_pos.mp (by omega)
  have he:=G.E_dim hn
  have h3:Module.finrank K G.E=3:=by omega
  apply Submodule.eq_of_le_of_finrank_le
  · rintro B ⟨x,rfl⟩
    obtain ⟨z,hz,hz'⟩:=G.plane_coeff_of_mem x (hx x)
    rw [hz']
    exact zeroXPlane_mem _ _ _ hz
  · rw [zeroXPlane_rank G.θ G.η G.θNZ G.ηNZ,LinearMap.finrank_range_of_inj G.physical_inj,h3]

theorem both_pure_params (hJ:J.card=4) (hx:∀x:G.E,G.physical x 1 0=0)
    (hp:G.p 0=0) (hq:G.q 0=0):G.η 0*(G.θ 0+D.C.x 1*G.θ 1)=0∧G.θ 0*(G.η 0-D.C.x 5*G.η 1)=0:=by
  let B:=planeMatrix G.θ G.η ![0,0,0,1]
  have hm:B∈G.physical.range:=by
    rw [G.physical_range_eq_Xzero hJ hx]
    exact zeroXPlane_mem _ _ _ rfl
  obtain ⟨x,hxB⟩:=hm
  have ht:=G.doubleTop_line x
  rw [hxB] at ht
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ht
  have h01:=congrFun (congrFun hc (0:Fin 2)) (1:Fin 2)
  have h10:=congrFun (congrFun hc (1:Fin 2)) (0:Fin 2)
  change _=M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) B 0 1 at h01
  change _=M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) B 1 0 at h10
  dsimp only [B] at h01 h10
  rw [doubleTop_planeMatrix] at h01 h10
  constructor
  · simpa [Matrix.smul_apply,Matrix.vecMulVec_apply,hp,smul_eq_mul] using h01.symm
  · simpa [Matrix.smul_apply,Matrix.vecMulVec_apply,hq,smul_eq_mul] using h10.symm

end VFullactiveGroup
#print axioms zeroXPlane_rank
#print axioms groupPlane_left_zero
#print axioms groupPlane_right_zero
#print axioms VFullactiveGroup.physical_range_eq_Xzero
#print axioms VFullactiveGroup.both_pure_params
end M3TwoTriangle
