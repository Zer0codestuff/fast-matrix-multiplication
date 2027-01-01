import H5ScalarJointRestriction

/-! A genuinely independent two-dimensional response with common
short evaluation line has an affine basis, normalized at any two
nonzero nodes. The resulting group coefficients are actual scalar
coordinates of the physical response space. -/
noncomputable section
namespace M3Integration
open Classical Module
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

theorem joint_line_basis_exists (A B:X→ₗ[F]Y) (v:Y) (hv:v≠0)
    (x y:X) (t s:F) (hts:t≠s) (a b:F) (ha:a≠0) (hb:b≠0)
    (hx:A x=a • v) (hy:A y=b • v)
    (hBx:B x=t • A x) (hBy:B y=s • A y):
    ∃ f g:X,A f=v∧A g=0∧B f=0∧B g=v := by
  let x':X:=a⁻¹ • x
  let y':X:=b⁻¹ • y
  let g:X:=(s-t)⁻¹ • (y'-x')
  let f:X:=x'-t • g
  have hxA:A x'=v:=by simp [x',map_smul,hx,smul_smul,ha]
  have hyA:A y'=v:=by simp [y',map_smul,hy,smul_smul,hb]
  have hxB:B x'=t • v:=by
    rw [show B x'=a⁻¹ • B x from map_smul _ _ _,hBx,hx,smul_smul,smul_smul]
    rw [show a⁻¹*t*a=t from by field_simp [ha]]
  have hyB:B y'=s • v:=by
    rw [show B y'=b⁻¹ • B y from map_smul _ _ _,hBy,hy,smul_smul,smul_smul]
    rw [show b⁻¹*s*b=s from by field_simp [hb]]
  have hgA:A g=0:=by simp [g,map_smul,map_sub,hyA,hxA]
  have hgB:B g=v:=by
    change B ((s-t)⁻¹ • (y'-x'))=v
    rw [map_smul,map_sub,hyB,hxB,←sub_smul,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hts.symm),one_smul]
  refine ⟨f,g,?_,hgA,?_,hgB⟩ <;> simp [f,map_sub,map_smul,hxA,hgA,hxB,hgB]

theorem joint_line_scalar_of_relation (A B:X→ₗ[F]Y) (v:Y)
    (hA:A.range=F∙v)
    (hJoint:Function.Injective (jointShortEval A B))
    (f g:X) (hf:A f=v) (hfg:A g=0) (hgf:B f=0) (hg:B g=v)
    (x:X) (t:F) (hx:B x=t • A x):
    ∃ c:F,x=c • (f+t • g) := by
  have hw:A x∈F∙v:=by rw [←hA];exact ⟨x,rfl⟩
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hw
  refine ⟨c,hJoint ?_⟩
  change (A x,B x)=(A (c • (f+t • g)),B (c • (f+t • g)))
  rw [map_smul,map_smul,map_add,map_add,map_smul,map_smul,hf,hfg,hgf,hg,smul_zero,add_zero,zero_add,hx,←hc,smul_comm c t]

set_option pp.fullNames true
#print axioms joint_line_basis_exists
#print axioms joint_line_scalar_of_relation
end M3Integration
