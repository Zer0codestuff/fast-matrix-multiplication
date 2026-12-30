import NormalSavingNormalExpansion
/-! Three distinct saving rows in a two-dimensional normal span force
a common physical normal column. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K]

theorem outer_row_line_of_nonzero_eq (a r b s:Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hs:s≠0)
    (he:Matrix.vecMulVec a r=Matrix.vecMulVec b s):K∙r=K∙s:=by
  obtain ⟨p,hp⟩:=exists_nonzero_coord ha
  have hrow:r=(b p/a p) • s:=by
    funext j
    have hh:=congrFun (congrFun he p) j
    change a p*r j=b p*s j at hh
    change r j=(b p/a p)*s j
    field_simp [hp]
    linear_combination hh
  have hc:b p/a p≠0:=by intro he;rw [he,zero_smul] at hrow;exact hr hrow
  rw [hrow,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

theorem outer_column_line_of_nonzero_eq (a r b s:Fin 3→K)
    (hr:r≠0) (ha:a≠0) (hb:b≠0)
    (he:Matrix.vecMulVec a r=Matrix.vecMulVec b s):K∙a=K∙b:=by
  have hh:=congrArg Matrix.transpose he
  simp only [Matrix.transpose_vecMulVec] at hh
  exact outer_row_line_of_nonzero_eq r a s b hr ha hb hh

theorem two_saving_directions_shared_column (t0 t1 r0 r1 a b:Fin 3→K)
    (ht0:t0≠0) (ht1:t1≠0) (hr0:r0≠0) (hr1:r1≠0) (ha:a≠0) (hb:b≠0)
    (hr:LinearIndependent K (![r0,r1]:Fin 2→Fin 3→K))
    (hb0:K∙b≠K∙r0) (hb1:K∙b≠K∙r1) (c0 c1:K)
    (he:c0 • Matrix.vecMulVec t0 r0+c1 • Matrix.vecMulVec t1 r1=Matrix.vecMulVec a b):K∙t0=K∙t1:=by
  have hc0:c0≠0:=by
    intro hz
    rw [hz,zero_smul,zero_add,← Matrix.smul_vecMulVec] at he
    exact hb1 (outer_row_line_of_nonzero_eq a b (c1 • t1) r1 ha hb hr1 he.symm)
  have hc1:c1≠0:=by
    intro hz
    rw [hz,zero_smul,add_zero,← Matrix.smul_vecMulVec] at he
    exact hb0 (outer_row_line_of_nonzero_eq a b (c0 • t0) r0 ha hb hr0 he.symm)
  by_contra hn
  have ht:LinearIndependent K (![c0 • t0,c1 • t1]:Fin 2→Fin 3→K):=by
    apply independent_of_distinct_lines (smul_ne_zero hc0 ht0) (smul_ne_zero hc1 ht1)
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0),Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc1)]
    exact hn
  have hh:=outer_sum_rank_ge_two (c0 • t0) (c1 • t1) r0 r1 ht hr
  rw [Matrix.smul_vecMulVec,Matrix.smul_vecMulVec,he] at hh
  have h1:=Matrix.rank_vecMulVec_le a b
  omega

theorem normal_column_of_two_shared (t0 t1 r0 r1 a b:Fin 3→K)
    (ht0:t0≠0) (ht1:t1≠0) (ha:a≠0) (hb:b≠0)
    (ht:K∙t0=K∙t1) (c0 c1:K)
    (he:c0 • Matrix.vecMulVec t0 r0+c1 • Matrix.vecMulVec t1 r1=Matrix.vecMulVec a b):K∙a=K∙t0:=by
  obtain ⟨d,hd0,hd⟩:=scalar_of_equal_line ht1 ht
  have he2:Matrix.vecMulVec t0 (c0 • r0+(c1*d) • r1)=Matrix.vecMulVec a b:=by
    ext p q
    have hh:=congrFun (congrFun he p) q
    rw [hd] at hh
    simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
    linear_combination hh
  exact outer_column_line_of_nonzero_eq a b t0 _ hb ha ht0 he2.symm

#print axioms two_saving_directions_shared_column
#print axioms normal_column_of_two_shared
end M3Foundation
