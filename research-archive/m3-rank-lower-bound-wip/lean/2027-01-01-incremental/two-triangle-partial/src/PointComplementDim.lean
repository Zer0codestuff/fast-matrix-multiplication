import PointProjectionBudget
import FullPointSixCapacity

/-! Projecting away a fixed full physical pointbank. The span of
literal factors enlarged by that pointbank has dimension exactly
three plus the projected span, without any arbitrary span-four
capacity. This is the no-coloop guard and the ratio-space cap used
in the common-top exclusion. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter M3Integration
open scoped Matrix BigOperators
variable {K I X Y:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem span_plus_kernel_dim (π:X→ₗ[K]Y) (u:I→X) (G:Finset I):
    Module.finrank K ↥(π.ker⊔labelSpan (K:=K) u G)=
      Module.finrank K π.ker+Module.finrank K (labelSpan (K:=K) (fun i=>π (u i)) G):=by
  classical
  let H:=π.ker
  let S:=labelSpan (K:=K) u G
  let E:=H⊔S
  let f:=π.comp E.subtype
  have himg:f.range=labelSpan (K:=K) (fun i=>π (u i)) G:=by
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_sup]
    have hz:H.map π=⊥:=by
      apply le_antisymm _ bot_le
      rintro y ⟨x,hx,rfl⟩
      have he:π x=0:=LinearMap.mem_ker.mp hx
      simpa using he
    rw [hz,bot_sup_eq,show S=labelSpan (K:=K) u G from rfl,labelSpan,Submodule.map_span]
    congr 1
    ext y;constructor
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨u i,⟨i,rfl⟩,rfl⟩
  have hk:f.ker.map E.subtype=H:=by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    · intro x hx
      have hxE:x∈E:=(le_sup_left : H≤E) hx
      refine ⟨⟨x,hxE⟩,?_,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
  have hd:Module.finrank K f.ker=Module.finrank K H:=by
    rw [←hk]
    exact (Submodule.equivMapOfInjective _ E.subtype_injective _).finrank_eq
  have he:=LinearMap.finrank_range_add_finrank_ker f
  rw [himg,hd] at he
  change Module.finrank K E=Module.finrank K H+Module.finrank K (labelSpan (K:=K) (fun i=>π (u i)) G)
  omega

variable [IsAlgClosed K]

def topTwoRows:Mat3 K→ₗ[K](Fin 6→K) where
  toFun M:=![M 0 0,M 0 1,M 0 2,M 1 0,M 1 1,M 1 2]
  map_add' M N:=by funext i;fin_cases i <;>rfl
  map_smul' c M:=by funext i;fin_cases i <;>rfl

theorem topTwoRows_ker: (topTwoRows (K:=K)).ker=pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K):=by
  apply le_antisymm
  · intro M hM
    have he:topTwoRows M=0:=LinearMap.mem_ker.mp hM
    intro j
    refine Submodule.mem_span_singleton.mpr ⟨M 2 j,?_⟩
    have h0:M 0 j=0:=by
      fin_cases j
      · exact congrFun he (0:Fin 6)
      · exact congrFun he (1:Fin 6)
      · exact congrFun he (2:Fin 6)
    have h1:M 1 j=0:=by
      fin_cases j
      · exact congrFun he (3:Fin 6)
      · exact congrFun he (4:Fin 6)
      · exact congrFun he (5:Fin 6)
    funext p;fin_cases p <;>simp [Matrix.col,h0,h1,Pi.smul_apply,smul_eq_mul]
  · intro M hM
    apply LinearMap.mem_ker.mpr
    have hz (j:Fin 3):M 0 j=0∧M 1 j=0:=by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM j)
      exact ⟨by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (0:Fin 3)).symm,
        by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (1:Fin 3)).symm⟩
    funext i;fin_cases i
    · exact (hz 0).1
    · exact (hz 1).1
    · exact (hz 2).1
    · exact (hz 0).2
    · exact (hz 1).2
    · exact (hz 2).2

theorem topTwoRows_ker_dim:Module.finrank K (topTwoRows (K:=K)).ker=3:=by
  rw [topTwoRows_ker,pointBank_finrank]
  · simp
  · intro he;have hh:=congrFun he (2:Fin 3);simpa using hh

#print axioms span_plus_kernel_dim
#print axioms topTwoRows_ker
#print axioms topTwoRows_ker_dim
end M3TwoTriangle
