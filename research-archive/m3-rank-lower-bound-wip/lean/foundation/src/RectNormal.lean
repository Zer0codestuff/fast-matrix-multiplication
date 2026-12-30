import YangPhysical
/-! Rank-two-normal generic fiber selection, by infinite pigeonhole and
a binary quadratic identity rather than an algebraic-geometry assumption. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def rowNormal (f : Matrix P S K →ₗ[K] K) (r : S→K) :
    (P→K) →ₗ[K] K := f.comp (outerRightLin r)

theorem rowNormal_add (f : Matrix P S K →ₗ[K] K) (r s : S→K) :
    rowNormal f (r+s)=rowNormal f r+rowNormal f s := by
  apply LinearMap.ext
  intro a
  change f (Matrix.vecMulVec a (r+s)) =
    f (Matrix.vecMulVec a r)+f (Matrix.vecMulVec a s)
  rw [Matrix.vecMulVec_add,map_add]

theorem rowNormal_smul (f : Matrix P S K →ₗ[K] K) (c : K) (r : S→K) :
    rowNormal f (c • r)=c • rowNormal f r := by
  apply LinearMap.ext
  intro a
  change f (Matrix.vecMulVec a (c • r)) = c • f (Matrix.vecMulVec a r)
  rw [Matrix.vecMulVec_smul,map_smul]

theorem rowNormal_sub (f : Matrix P S K →ₗ[K] K) (r s : S→K) :
    rowNormal f (r-s)=rowNormal f r-rowNormal f s := by
  apply LinearMap.ext
  intro a
  change f (Matrix.vecMulVec a (r-s)) =
    f (Matrix.vecMulVec a r)-f (Matrix.vecMulVec a s)
  rw [Matrix.vecMulVec_sub,map_sub]

theorem rowNormal_exists (f : Matrix P S K →ₗ[K] K) (hf : f≠0) :
    ∃ r : S→K,rowNormal f r≠0 := by
  classical
  by_contra hn
  push Not at hn
  apply hf
  apply LinearMap.ext
  intro C
  have he : (∑ s : S,Matrix.vecMulVec (fun p => C p s) (Pi.single s (1 : K)))=C := by
    ext p q
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,mul_ite]
  rw [← he,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  exact LinearMap.congr_fun (hn (Pi.single s 1)) (fun p => C p s)

theorem form_proportional_of_ker {X : Type*} [AddCommGroup X] [Module K X]
    (f g : X→ₗ[K] K) (hf : f≠0) (hker : f.ker≤g.ker) :
    ∃ c : K,g=c • f := by
  obtain ⟨a,ha⟩ := nonzeroForm_surjective f hf 1
  refine ⟨g a,?_⟩
  apply LinearMap.ext
  intro x
  have hm : x-f x • a∈f.ker := by
    apply LinearMap.mem_ker.mpr
    simp [map_sub,map_smul,ha]
  have hh := LinearMap.mem_ker.mp (hker hm)
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  exact hh.trans (mul_comm _ _)

theorem row_decompose (s t x y : S→K)
    (hs : (⊤ : Submodule K (S→K))=Submodule.span K ({s,t} : Set (S→K)))
    (hx1 : dotProduct x s=1) (hx2 : dotProduct x t=0)
    (hy1 : dotProduct y s=0) (hy2 : dotProduct y t=1)
    (C : Matrix P S K) :
    C=Matrix.vecMulVec (C.mulVec x) s+Matrix.vecMulVec (C.mulVec y) t := by
  ext p r
  have hh := span_pair_coords s t x y (C p) hx1 hx2 hy1 hy2 (hs ▸ Submodule.mem_top)
  have he := congrFun hh r
  change C p r=dotProduct x (C p)*s r + dotProduct y (C p)*t r at he
  change C p r=dotProduct (C p) x*s r + dotProduct (C p) y*t r
  rwa [dotProduct_comm (C p) x,dotProduct_comm (C p) y]

theorem rowNormal_eq_of_basis (f g : Matrix P S K →ₗ[K] K)
    (s t x y : S→K)
    (hs : (⊤ : Submodule K (S→K))=Submodule.span K ({s,t} : Set (S→K)))
    (hx1 : dotProduct x s=1) (hx2 : dotProduct x t=0)
    (hy1 : dotProduct y s=0) (hy2 : dotProduct y t=1)
    (c : K) (h1 : rowNormal g s=c • rowNormal f s)
    (h2 : rowNormal g t=c • rowNormal f t) :
    g=c • f := by
  apply LinearMap.ext
  intro C
  have hd := row_decompose s t x y hs hx1 hx2 hy1 hy2 C
  rw [hd,map_add]
  have h1' := LinearMap.congr_fun h1 (C.mulVec x)
  have h2' := LinearMap.congr_fun h2 (C.mulVec y)
  change g (Matrix.vecMulVec (C.mulVec x) s)=c*f (Matrix.vecMulVec (C.mulVec x) s) at h1'
  change g (Matrix.vecMulVec (C.mulVec y) t)=c*f (Matrix.vecMulVec (C.mulVec y) t) at h2'
  change _=c*f _
  rw [map_add,h1',h2',mul_add]

/-- If a linear-form pencil is proportional to a nondegenerate normal
pencil at three distinct parameters, it is the same constant multiple. -/
theorem three_pencil_proportional {X : Type*} [AddCommGroup X] [Module K X]
    (N M L R : X→ₗ[K] K)
    (hM : M≠0) (hNM : ∀ c : K,N≠c • M)
    (u v w c0 c1 c2 : K) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : L+u • R=c0 • (N+u • M))
    (hv : L+v • R=c1 • (N+v • M))
    (hw : L+w • R=c2 • (N+w • M)) :
    L=c0 • N ∧ R=c0 • M := by
  have hsurj := pairForm_surjective M N hM hNM
  obtain ⟨a,ha⟩ := hsurj (0,1)
  obtain ⟨b,hb⟩ := hsurj (1,0)
  have haM : M a=0 := congrArg Prod.fst ha
  have haN : N a=1 := congrArg Prod.snd ha
  have hbM : M b=1 := congrArg Prod.fst hb
  have hbN : N b=0 := congrArg Prod.snd hb
  have eval1 (z c : K) (he : L+z • R=c • (N+z • M)) :
      L a+z*R a=c := by
    have hh := LinearMap.congr_fun he a
    change L a+z*R a=c*(N a+z*M a) at hh
    rwa [haM,haN,mul_zero,add_zero,mul_one] at hh
  have eval2 (z c : K) (he : L+z • R=c • (N+z • M)) :
      L b+z*R b=z*c := by
    have hh := LinearMap.congr_fun he b
    change L b+z*R b=c*(N b+z*M b) at hh
    rwa [hbN,hbM,mul_one,zero_add,mul_comm c z] at hh
  have eu : R a*u^2+(L a-R b)*u-L b=0 := by
    linear_combination u*(eval1 u c0 hu)-(eval2 u c0 hu)
  have ev : R a*v^2+(L a-R b)*v-L b=0 := by
    linear_combination v*(eval1 v c1 hv)-(eval2 v c1 hv)
  have ew : R a*w^2+(L a-R b)*w-L b=0 := by
    linear_combination w*(eval1 w c2 hw)-(eval2 w c2 hw)
  have ep : (u-v)*(R a*(u+v)+L a-R b)=0 := by linear_combination eu-ev
  have eq : (u-w)*(R a*(u+w)+L a-R b)=0 := by linear_combination eu-ew
  have ep' := (mul_eq_zero.mp ep).resolve_left (sub_ne_zero.mpr huv)
  have eq' := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr huw)
  have eh : R a*(v-w)=0 := by linear_combination ep'-eq'
  have hRa := (mul_eq_zero.mp eh).resolve_right (sub_ne_zero.mpr hvw)
  have ec1 : c1=c0 := by
    have h0 := eval1 u c0 hu
    have h1 := eval1 v c1 hv
    rw [hRa,mul_zero,add_zero] at h0 h1
    exact h1.symm.trans h0
  rw [ec1] at hv
  have hr : R=c0 • M := by
    apply LinearMap.ext
    intro z
    have h0 := LinearMap.congr_fun hu z
    have h1 := LinearMap.congr_fun hv z
    change L z+u*R z=c0*(N z+u*M z) at h0
    change L z+v*R z=c0*(N z+v*M z) at h1
    change R z=c0*M z
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination h0-h1
  refine ⟨?_,hr⟩
  apply LinearMap.ext
  intro z
  have h0 := LinearMap.congr_fun hu z
  have h1 := LinearMap.congr_fun hr z
  change L z+u*R z=c0*(N z+u*M z) at h0
  change R z=c0*M z at h1
  change L z=c0*N z
  linear_combination h0-u*h1

/-- Every nontrivial coefficient has a simultaneous nontrivial restriction
to one of the rank-one fibers of a nondegenerate normal. -/
theorem generic_row_fiber
    {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K))
    (f : Matrix P S K →ₗ[K] K) (hEf : E≤f.ker)
    (hn : ∀ i∈G,coeffForm T E i≠0)
    (s t x y : S→K)
    (hs : (⊤ : Submodule K (S→K))=Submodule.span K ({s,t} : Set (S→K)))
    (hx1 : dotProduct x s=1) (hx2 : dotProduct x t=0)
    (hy1 : dotProduct y s=0) (hy2 : dotProduct y t=1)
    (hM : rowNormal f t≠0) (hNM : ∀ c : K,rowNormal f s≠c • rowNormal f t) :
    ∃ u : K,∀ i∈G,∃ a : P→K,(rowNormal f (s+u • t)) a=0 ∧
      T.gamma (Matrix.vecMulVec a (s+u • t)) i≠0 := by
  classical
  by_contra hn0
  push Not at hn0
  choose i hi hbad using hn0
  let gammaForm (i : I) : Matrix P S K →ₗ[K] K := (LinearMap.proj i).comp T.gammaLin
  have hnrow (u : K) : rowNormal f (s+u • t)≠0 := by
    rw [rowNormal_add,rowNormal_smul]
    intro he
    apply hNM (-u)
    apply LinearMap.ext
    intro a
    have hh := LinearMap.congr_fun he a
    change rowNormal f s a+u*rowNormal f t a=0 at hh
    change rowNormal f s a=(-u)*rowNormal f t a
    linear_combination hh
  have hprop (u : K) : ∃ c : K,rowNormal (gammaForm (i u)) (s+u • t)=
      c • rowNormal f (s+u • t) := by
    apply form_proportional_of_ker _ _ (hnrow u)
    intro a ha
    exact hbad u a (LinearMap.mem_ker.mp ha)
  choose c hc using hprop
  obtain ⟨j,hj⟩ := Finite.exists_infinite_fiber i
  have hj' : (i ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hj
  obtain ⟨u,hu,_⟩ := hj'.exists_notMem_finset (∅ : Finset K)
  obtain ⟨v,hv,hvu⟩ := hj'.exists_notMem_finset ({u} : Finset K)
  obtain ⟨w,hw,hwu⟩ := hj'.exists_notMem_finset ({u,v} : Finset K)
  have huv : u≠v := fun he => hvu (by simp [← he])
  have huw : u≠w := fun he => hwu (by simp [← he])
  have hvw : v≠w := fun he => hwu (by simp [← he])
  have hu' : i u=j := hu
  have hv' : i v=j := hv
  have hw' : i w=j := hw
  have h1 := hc u
  have h2 := hc v
  have h3 := hc w
  rw [hu',rowNormal_add,rowNormal_smul,rowNormal_add,rowNormal_smul] at h1
  rw [hv',rowNormal_add,rowNormal_smul,rowNormal_add,rowNormal_smul] at h2
  rw [hw',rowNormal_add,rowNormal_smul,rowNormal_add,rowNormal_smul] at h3
  have hh := three_pencil_proportional (rowNormal f s) (rowNormal f t)
    (rowNormal (gammaForm j) s) (rowNormal (gammaForm j) t) hM hNM u v w
    (c u) (c v) (c w) huv huw hvw h1 h2 h3
  have he := rowNormal_eq_of_basis f (gammaForm j) s t x y hs hx1 hx2 hy1 hy2 (c u) hh.1 hh.2
  have hjG : j∈G := hu' ▸ hi u
  apply hn j hjG
  apply LinearMap.ext
  intro v
  have hh' := LinearMap.congr_fun he v.val
  have hf0 := LinearMap.mem_ker.mp (hEf v.property)
  change T.gamma v.val j=c u*f v.val at hh'
  rw [hf0,mul_zero] at hh'
  exact hh'

#print axioms rowNormal_exists
#print axioms three_pencil_proportional
#print axioms generic_row_fiber
end M3Native
