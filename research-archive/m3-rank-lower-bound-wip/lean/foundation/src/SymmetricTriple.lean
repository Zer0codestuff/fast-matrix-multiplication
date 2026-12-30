import NativeKoszul
/-! Explicit invertible symmetric 2-by-2 native Koszul block, all fields. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def pairEmbed (a b : P → K) : ((Q → K) × (Q → K)) →ₗ[K] Matrix P Q K where
  toFun v := Matrix.vecMulVec a v.1 + Matrix.vecMulVec b v.2
  map_add' u v := by
    ext p q
    change a p*(u.1 q+v.1 q)+b p*(u.2 q+v.2 q)=
      (a p*u.1 q+b p*u.2 q)+(a p*v.1 q+b p*v.2 q)
    ring
  map_smul' t v := by
    ext p q
    change a p*(t*v.1 q)+b p*(t*v.2 q)=t*(a p*v.1 q+b p*v.2 q)
    ring

theorem pairEmbed_injective (a b x y : P → K)
    (hxa : dotProduct x a=1) (hxb : dotProduct x b=0)
    (hya : dotProduct y a=0) (hyb : dotProduct y b=1) :
    Function.Injective (pairEmbed (Q := Q) a b) := by
  intro r s he
  apply Prod.ext
  · have hh := congrArg (Matrix.vecMul x) he
    change x ᵥ* (Matrix.vecMulVec a r.1 + Matrix.vecMulVec b r.2) =
      x ᵥ* (Matrix.vecMulVec a s.1 + Matrix.vecMulVec b s.2) at hh
    simpa [Matrix.vecMul_add,Matrix.vecMul_vecMulVec,hxa,hxb] using hh
  · have hh := congrArg (Matrix.vecMul y) he
    change y ᵥ* (Matrix.vecMulVec a r.1 + Matrix.vecMulVec b r.2) =
      y ᵥ* (Matrix.vecMulVec a s.1 + Matrix.vecMulVec b s.2) at hh
    simpa [Matrix.vecMul_add,Matrix.vecMul_vecMulVec,hya,hyb] using hh

section TripleMaps
variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def mapTriple (f : X →ₗ[K] Y) : Triple X →ₗ[K] Triple Y where
  toFun v := (f v.1,f v.2.1,f v.2.2)
  map_add' a b := by apply Prod.ext; exact map_add _ _ _; apply Prod.ext <;> exact map_add _ _ _
  map_smul' t a := by apply Prod.ext; exact map_smul _ _ _; apply Prod.ext <;> exact map_smul _ _ _

theorem mapTriple_injective (f : X →ₗ[K] Y) (hf : Function.Injective f) :
    Function.Injective (mapTriple f) := by
  intro v w he
  apply Prod.ext
  · exact hf (congrArg Prod.fst he)
  · apply Prod.ext
    · exact hf (congrArg (fun t : Triple Y => t.2.1) he)
    · exact hf (congrArg (fun t : Triple Y => t.2.2) he)

end TripleMaps

def symSmall (v : Triple ((Q → K) × (Q → K))) :
    Triple ((Q → K) × (Q → K)) :=
  ((v.2.2.2,v.2.2.1-v.2.1.2),(-v.2.2.1,v.1.2),(v.2.1.1-v.1.2,-v.1.1))

theorem symSmall_injective : Function.Injective (symSmall (Q := Q) (K := K)) := by
  let inv (w : Triple ((Q → K) × (Q → K))) : Triple ((Q → K) × (Q → K)) :=
    ((-w.2.2.2,w.2.1.2),(w.2.2.1+w.2.1.2,-w.2.1.1-w.1.2),(-w.2.1.1,w.1.1))
  have h : Function.LeftInverse inv symSmall := by
    intro v
    simp [inv,symSmall]
  exact h.injective

theorem symmetric_native_block
    (a b : P → K) (s t x y : S → K)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1)
    (v : Triple ((Q → K) × (Q → K))) :
    nativeKoszul (Q := Q) (Matrix.vecMulVec a s)
      (Matrix.vecMulVec a t+Matrix.vecMulVec b s)
      (Matrix.vecMulVec b t) (mapTriple (pairEmbed x y) v) =
      mapTriple (pairEmbed a b) (symSmall v) := by
  have h1 (r w : Q → K) : Matrix.vecMulVec a s * (Matrix.vecMulVec x r+Matrix.vecMulVec y w) =
      Matrix.vecMulVec a r := by
    rw [Matrix.mul_add,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,hsx,hsy]
    simp
  have h2 (r w : Q → K) : (Matrix.vecMulVec a t+Matrix.vecMulVec b s) *
      (Matrix.vecMulVec x r+Matrix.vecMulVec y w) =
      Matrix.vecMulVec a w+Matrix.vecMulVec b r := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp [Matrix.vecMulVec_mul_vecMulVec,hsx,hsy,htx,hty]
  have h3 (r w : Q → K) : Matrix.vecMulVec b t * (Matrix.vecMulVec x r+Matrix.vecMulVec y w) =
      Matrix.vecMulVec b w := by
    rw [Matrix.mul_add,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,htx,hty]
    simp
  apply Prod.ext
  · change -(Matrix.vecMulVec b t)*(Matrix.vecMulVec x v.2.1.1+Matrix.vecMulVec y v.2.1.2)+
        (Matrix.vecMulVec a t+Matrix.vecMulVec b s)*(Matrix.vecMulVec x v.2.2.1+Matrix.vecMulVec y v.2.2.2) =
      Matrix.vecMulVec a v.2.2.2+Matrix.vecMulVec b (v.2.2.1-v.2.1.2)
    rw [Matrix.neg_mul,h3,h2]
    ext p q
    change -(b p*v.2.1.2 q)+(a p*v.2.2.2 q+b p*v.2.2.1 q)=
      a p*v.2.2.2 q+b p*(v.2.2.1 q-v.2.1.2 q)
    ring
  · apply Prod.ext
    · change Matrix.vecMulVec b t*(Matrix.vecMulVec x v.1.1+Matrix.vecMulVec y v.1.2)-
          Matrix.vecMulVec a s*(Matrix.vecMulVec x v.2.2.1+Matrix.vecMulVec y v.2.2.2) =
        Matrix.vecMulVec a (-v.2.2.1)+Matrix.vecMulVec b v.1.2
      rw [h3,h1]
      ext p q
      change b p*v.1.2 q-a p*v.2.2.1 q=a p*(-v.2.2.1 q)+b p*v.1.2 q
      ring
    · change -(Matrix.vecMulVec a t+Matrix.vecMulVec b s)*
          (Matrix.vecMulVec x v.1.1+Matrix.vecMulVec y v.1.2)+
          Matrix.vecMulVec a s*(Matrix.vecMulVec x v.2.1.1+Matrix.vecMulVec y v.2.1.2) =
        Matrix.vecMulVec a (v.2.1.1-v.1.2)+Matrix.vecMulVec b (-v.1.1)
      rw [Matrix.neg_mul,h2,h1]
      ext p q
      change -(a p*v.1.2 q+b p*v.1.1 q)+a p*v.2.1.1 q =
        a p*(v.2.1.1 q-v.1.2 q)+b p*(-v.1.1 q)
      ring

/-- If three test matrices are the symmetric triple on two independent
column and row directions, their native Koszul flattening has rank at
least six times the inner width. -/
theorem symmetric_native_rank (a b ap bp : P → K) (s t x y : S → K)
    (hpa : dotProduct ap a=1) (hpb : dotProduct ap b=0)
    (hqa : dotProduct bp a=0) (hqb : dotProduct bp b=1)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1) :
    6*Fintype.card Q ≤ Module.finrank K (nativeKoszul (Q := Q)
      (Matrix.vecMulVec a s) (Matrix.vecMulVec a t+Matrix.vecMulVec b s) (Matrix.vecMulVec b t)).range := by
  let f := mapTriple (pairEmbed (Q := Q) x y)
  let g := nativeKoszul (Q := Q) (Matrix.vecMulVec a s)
    (Matrix.vecMulVec a t+Matrix.vecMulVec b s) (Matrix.vecMulVec b t)
  have hi : Function.Injective (g.comp f) := by
    intro v w he
    change g (f v)=g (f w) at he
    have hv := symmetric_native_block a b s t x y hsx hsy htx hty v
    have hw := symmetric_native_block a b s t x y hsx hsy htx hty w
    change g (f v)=_ at hv
    change g (f w)=_ at hw
    rw [hv,hw] at he
    exact symSmall_injective (mapTriple_injective _ (pairEmbed_injective a b ap bp hpa hpb hqa hqb) he)
  have hd := (LinearEquiv.ofInjective _ hi).finrank_eq
  have hu := rank_comp_le_left f g
  have hdim : Module.finrank K (Triple ((Q → K) × (Q → K))) = 6*Fintype.card Q := by
    simp only [Triple,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
    omega
  rw [hdim] at hd
  exact le_trans (le_of_eq hd) hu

theorem symmetric_test_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (a b ap bp : P → K) (s t x y : S → K)
    (hpa : dotProduct ap a=1) (hpb : dotProduct ap b=0)
    (hqa : dotProduct bp a=0) (hqb : dotProduct bp b=1)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1)
    (hz : ∀ i ∉ G, T.gamma (Matrix.vecMulVec a s) i=0 ∧
      T.gamma (Matrix.vecMulVec a t+Matrix.vecMulVec b s) i=0 ∧
      T.gamma (Matrix.vecMulVec b t) i=0) : 3*Fintype.card Q ≤ G.card := by
  have hl := symmetric_native_rank (Q := Q) a b ap bp s t x y hpa hpb hqa hqb hsx hsy htx hty
  have hu := nativeKoszul_rank_upper h G _ _ _ hz
  omega

#print axioms pairEmbed_injective
#print axioms symSmall_injective
#print axioms symmetric_native_block
#print axioms symmetric_native_rank
#print axioms symmetric_test_support
end M3Native
