import TwoTriangleDualWordRange

/-! A rank-two coefficient kernel is removed by the two actual owned
solo evaluations. Normalized physical tests lift the whole coefficient
word space uniquely. This generic lemma does not use a graph argument. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K X Z:Type*} [Field K]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

structure TestNormalizer (b:X→ₗ[K]Z) where
  s₀:X→ₗ[K]K
  s₁:X→ₗ[K]K
  a:X
  c:X
  ba:b a=0
  bc:b c=0
  s₀a:s₀ a=1
  s₀c:s₀ c=0
  s₁a:s₁ a=0
  s₁c:s₁ c=1
  kerTwo:Module.finrank K b.ker=2

namespace TestNormalizer
variable {b:X→ₗ[K]Z} (N:TestNormalizer b)

def normalSpace:Submodule K X:=N.s₀.ker⊓N.s₁.ker
def normalize (x:X):X:=x-N.s₀ x • N.a-N.s₁ x • N.c

theorem normalize_coeff (x:X):b (N.normalize x)=b x:=by
  simp [normalize,map_sub,map_smul,N.ba,N.bc]
theorem normalize_mem (x:X):N.normalize x∈N.normalSpace:=by
  constructor
  · apply LinearMap.mem_ker.mpr
    simp [normalize,map_sub,map_smul,N.s₀a,N.s₀c,smul_eq_mul]
  · apply LinearMap.mem_ker.mpr
    simp [normalize,map_sub,map_smul,N.s₁a,N.s₁c,smul_eq_mul]

theorem old_span_eq_ker:Submodule.span K (Set.range (![N.a,N.c]:Fin 2→X))=b.ker:=by
  have hc:N.c≠0:=by
    intro hz;have he:=N.s₁c;rw [hz,map_zero] at he;exact zero_ne_one he
  have hli:LinearIndependent K (![N.a,N.c]:Fin 2→X):=by
    apply linearIndependent_fin2.mpr
    refine ⟨hc,?_⟩
    intro t ht
    have he:=congrArg N.s₀ ht
    simp [map_smul,N.s₀a,N.s₀c] at he
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · exact N.ba
    · exact N.bc
  · simp [finrank_span_eq_card hli,N.kerTwo]

theorem normalized_zero (x:X) (hx:x∈N.normalSpace) (hb:b x=0):x=0:=by
  have hker:x∈b.ker:=LinearMap.mem_ker.mpr hb
  rw [←N.old_span_eq_ker,←bankMap_range] at hker
  obtain ⟨d,hd⟩:=hker
  change (∑ i:Fin 2,d i • (![N.a,N.c]:Fin 2→X) i)=x at hd
  have he:d 0 • N.a+d 1 • N.c=x:=by simpa [Fin.sum_univ_succ] using hd
  have hs₀:N.s₀ x=0:=LinearMap.mem_ker.mp hx.1
  have hs₁:N.s₁ x=0:=LinearMap.mem_ker.mp hx.2
  have h0:=congrArg N.s₀ he
  have h1:=congrArg N.s₁ he
  have hd0:d 0=0:=by simpa [map_add,map_smul,N.s₀a,N.s₀c,hs₀,smul_eq_mul] using h0
  have hd1:d 1=0:=by simpa [map_add,map_smul,N.s₁a,N.s₁c,hs₁,smul_eq_mul] using h1
  rw [←he,hd0,hd1,zero_smul,zero_smul,zero_add]

def normalMap:N.normalSpace→ₗ[K] Z:=b.comp N.normalSpace.subtype

theorem normalMap_injective:Function.Injective N.normalMap:=by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply N.normalized_zero
  · exact Submodule.sub_mem _ x.property y.property
  · change b x.val=b y.val at he
    rw [map_sub,he,sub_self]

theorem normalMap_range:N.normalMap.range=b.range:=by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩;exact ⟨x.val,rfl⟩
  · rintro y ⟨x,rfl⟩
    exact ⟨⟨N.normalize x,N.normalize_mem x⟩,N.normalize_coeff x⟩

def testSection (W:Submodule K Z):Submodule K N.normalSpace:=W.comap N.normalMap

theorem section_map (W:Submodule K Z):
    (N.testSection W).map N.normalMap=W⊓b.range:=by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨hx,by rw [←N.normalMap_range];exact ⟨x,rfl⟩⟩
  · intro y hy
    have hr:y∈N.normalMap.range:=by rw [N.normalMap_range];exact hy.2
    obtain ⟨x,hx⟩:=hr
    exact ⟨x,by change N.normalMap x∈W;rw [hx];exact hy.1,hx⟩

theorem section_finrank (W:Submodule K Z):
    Module.finrank K (N.testSection W)=Module.finrank K ↥(W⊓b.range):=by
  rw [←N.section_map W]
  exact (Submodule.equivMapOfInjective _ N.normalMap_injective (N.testSection W)).finrank_eq

end TestNormalizer
#print axioms TestNormalizer.old_span_eq_ker
#print axioms TestNormalizer.normalMap_injective
#print axioms TestNormalizer.section_finrank
end M3TwoTriangle
