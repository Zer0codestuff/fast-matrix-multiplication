import PlaneSmallRank730
import CommonRowPairGroup
/-! A rank-one exterior beta group of two labels and a rank-one
literal U group cannot coexist with an already filled V rowbank. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rank_one_group_rebase730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:(Fin 3→K)) (hr:r≠0) (L:Finset (Fin 21)) (h3:L.card=3)
    (hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r))
    (i j:Fin 21) (hij:i≠j) (hi:i∉L) (hj:j∉L)
    (hu:Module.finrank K (activeU T {i,j})=1)
    (hv:Module.finrank K (exteriorBeta T r {i,j}).range=1):False:=by
  classical
  have hnU (i:Fin 21):T.U i≠0:= minimal_U_nonzero (exact_minimal21 h (by simp)) i
  have hspan:activeU T {i,j}=K∙T.U i:=by
    apply (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T _ i (by simp))) _).symm
    rw [hu,finrank_span_singleton (hnU i)]
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp
    (show T.U j∈K∙T.U i by rw [←hspan];exact activeU_mem T _ j (by simp))
  have hd0:d≠0:=by intro hz;apply hnU j;rw [←hd,hz,zero_smul]
  have hnot (i:Fin 21) (hi:i∉L):T.V i∉rowOnlyBank (K∙r):=by
    intro hm
    have hc:=exact_point_capacity3 h.reverse.rotate (by simp) r hr (insert i L)
      (by intro k hk;rcases Finset.mem_insert.mp hk with rfl|hm';exact hm;exact hrow _ hm')
    rw [Finset.card_insert_of_notMem hi,h3] at hc
    omega
  obtain ⟨B,hB,hβ⟩:=exists_rowpoint_separator r j (hnot j hj)
  let G:Finset (Fin 21):={i,j}
  let D:Submodule K ({k // k∈G}→K):=(exteriorBeta T r G).range
  let v:{k // k∈G}→K:=fun k=>T.beta B k
  let jj:{k // k∈G}:=⟨j,by simp [G]⟩
  let ii:{k // k∈G}:=⟨i,by simp [G]⟩
  have hvj:v jj≠0:=hβ
  have hv0:v≠0:=fun he=>hvj (congrFun he jj)
  have hvD:v∈D:=⟨⟨B,LinearMap.mem_ker.mpr (by rw [leftApply_eq_vecMul];exact hB)⟩,rfl⟩
  have hD:D=K∙v:=by
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvD) _).symm
    rw [finrank_span_singleton hv0,hv]
  let lam:K:= -v ii/v jj
  have hcomb: (T.V i+lam•T.V j).transpose∈pointBank r:=by
    apply opposite_annihilator_combo_rowbank r i j lam
    intro C hC
    have hc:(fun k:{k // k∈G}=>T.beta C k)∈D:=⟨⟨C,LinearMap.mem_ker.mpr (by rw [leftApply_eq_vecMul];exact hC)⟩,rfl⟩
    rw [hD] at hc
    obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp hc
    have hxi:=congrFun hx ii
    have hxj:=congrFun hx jj
    change x*v ii=T.beta C i at hxi
    change x*v jj=T.beta C j at hxj
    rw [←hxi,←hxj]
    dsimp [lam]
    field_simp [hvj] <;> ring
  exact pair_bank_rebase_contradiction h.reverse.rotate (pointBank r) 3
    (fun T' ht G hmem=>exact_point_capacity3 ht (by simp) r hr G hmem) L h3 hrow
    i j hij (hnot i hi) d lam hd0 (by change (T.U j).transpose=d•(T.U i).transpose;rw [←hd,Matrix.transpose_smul])
    (by change (T.V i).transpose+lam•(T.V j).transpose∈pointBank r
        simpa [Matrix.transpose_add,Matrix.transpose_smul] using hcomb)

#print axioms rank_one_group_rebase730
end M3Low223
