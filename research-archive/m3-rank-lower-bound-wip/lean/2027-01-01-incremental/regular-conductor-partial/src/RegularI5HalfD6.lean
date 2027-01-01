import RegularI5HalfCrossFibre
import RegularI5PureGroupMass
import RegularI5GroupMinimum
/-! At the f(theta)=0 rank-six projected profile, literal D cannot
have rank seven. Rank seven first excludes inactive labels; hence
every active-group selector is genuinely supported on that group.
The pure right fibre bound and two native common-row responses
then contradict the literal group minimum. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_pure_group_literal_bank_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hG16:G.card=16) (hJG:J⊆G)
    (a s k v f u w:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hv:v≠0)
    (hf:dotProduct f v≠0) (hu:u≠0) (hw:w∉K∙u)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (hBU:∀ i∈J,T.beta (Matrix.vecMulVec u f) i=0)
    (hBW:∀ i∈J,T.beta (Matrix.vecMulVec w f) i=0)
    (d:ℕ) (hd:1≤d∧d≤2) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→(T.V i).mulVec k=0∨T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hD:6≤Module.finrank K (literalDMap T G axes k).range)
    (hDJ:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range≤d+1):
    Module.finrank K (literalDMap T G axes k).range=6:=by
  classical
  have hIn:=I5_literal_inactive_budget hm.1 G hG16 k hk axes haxes hV hD
  by_contra hn
  have hD7:Module.finrank K (literalDMap T G axes k).range=7:=by omega
  have hAll(i:I)(hi:i∈G):(T.V i).mulVec k≠0:=by
    intro he
    have hh:i∈inactiveLiteralLabels T G k:=Finset.mem_filter.mpr ⟨hi,he⟩
    have hPos:=Finset.card_pos.mpr ⟨i,hh⟩
    omega
  have hOffZ(j:Fin d)(i:I)(hi:i∈G)(hn:i∉J):T.gamma (C j) i=0:=(hOff j i hi hn).resolve_left (hAll i hi)
  have hMin:=I5_right_group_minimum hm hi hAtoms G J hG hJG a s k v ha hs hv h3 hsub hV hU hDir hNZ hExt d hd C e hC hOffZ hDelta
  have hMass:=I5_right_group_point_test_dim_le_one hm.1 G J hG hJG a s k v f u w ha hs hk hv hf hu hw h3 hsub hV hDir hBU hBW
  have hAi:=retainedAlpha_injective_of_omitted_V_kernel hm.1 G k hk hV
  have hAD:=retained_alpha_literalD_kernel hm.1 G axes k haxes hV
  have hLift:=retainedAlphaSupport_dim_bound T G J hJG hG16 hAi axes k hAD
  omega

#print axioms I5_pure_group_literal_bank_six
end M3Atoms
