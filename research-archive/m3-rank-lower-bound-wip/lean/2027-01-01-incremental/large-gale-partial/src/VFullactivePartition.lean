import VFullactiveConstruction

/-! Complete the local full-active Gale group cap by counting actual fibres.
The partition has no missing labels, and its classes are genuine nonempty
fibres of a surjective map. No global incoming rank-three assumption is
needed. This is the count consequence of the exact local cap. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K}
variable {J:Type*} [Fintype J] [DecidableEq J]

def fullactiveGaleFiber (g:Fin 10→J) (j:J):Finset (Fin 10):=
  Finset.univ.filter (fun i=>g i=j)

theorem fullactiveGaleFiber_nonempty (g:Fin 10→J) (hg:Function.Surjective g) (j:J):
    (fullactiveGaleFiber g j).Nonempty:=by
  obtain ⟨i,hi⟩:=hg j
  exact ⟨i,by simp [fullactiveGaleFiber,hi]⟩

theorem fullactiveGaleFiber_disjoint (g:Fin 10→J) (j k:J) (hjk:j≠k):
    Disjoint (fullactiveGaleFiber g j) (fullactiveGaleFiber g k):=by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  have h1:g i=j:=(Finset.mem_filter.mp hi).2
  have h2:g i=k:=(Finset.mem_filter.mp hk).2
  exact hjk (h1.symm.trans h2)

theorem fullactiveGaleFiber_card_sum (g:Fin 10→J):
    (∑j:J,(fullactiveGaleFiber g j).card)=10:=by
  have h:=Finset.card_eq_sum_card_fiberwise (f:=g) (s:=Finset.univ) (t:=Finset.univ) (by simp)
  simpa [fullactiveGaleFiber] using h.symm

theorem fullactive_gale_partition_ge_five (g:Fin 10→J) (hg:Function.Surjective g)
    (G:∀j:J,VFullactiveGroup D (fullactiveGaleFiber g j)):
    5≤Fintype.card J:=by
  classical
  let n:J→ℕ:=fun j=>(fullactiveGaleFiber g j).card
  have hsum:∑j:J,n j=10:=fullactiveGaleFiber_card_sum g
  have hcap(j:J):n j≤3:=((G j).fullactive_group_cap (fullactiveGaleFiber_nonempty g hg j)).1
  by_cases h3:∃j:J,n j=3
  · obtain ⟨a,ha⟩:=h3
    have hrest(b:J)(hb:b≠a):n b≤2:=by
      by_contra hn
      have h3b:n b=3:=by have hh:=hcap b;omega
      exact (G a).two_disjoint_triples_impossible (G b) ha h3b
        (fullactiveGaleFiber_disjoint g a b (Ne.symm hb))
    have he:∑b∈Finset.univ.erase a,n b≤∑b∈Finset.univ.erase a,(2:ℕ):=by
      apply Finset.sum_le_sum
      intro b hb
      exact hrest b (Finset.mem_erase.mp hb).1
    have hsep: (∑b∈Finset.univ.erase a,n b)+n a=∑b:J,n b:=
      Finset.sum_erase_add _ _ (Finset.mem_univ a)
    have hc:(Finset.univ.erase a).card+1=Fintype.card J:=by
      have hh:=Finset.card_erase_add_one (Finset.mem_univ a)
      simpa using hh
    have htwos:(∑b∈Finset.univ.erase a,(2:ℕ))=2*(Finset.univ.erase a).card:=by simp [mul_comm]
    rw [htwos] at he
    omega
  · have hrest(j:J):n j≤2:=by
      have hh:=hcap j
      by_contra hn
      exact h3 ⟨j,by omega⟩
    have he:∑j:J,n j≤∑j:J,(2:ℕ):=Finset.sum_le_sum (fun j _=>hrest j)
    simp at he
    omega

theorem fullactive_actual_gale_fibres_ge_five (g:Fin 10→J) (hg:Function.Surjective g)
    (A:∀j:J,VActive D (fullactiveGaleFiber g j))
    (hl:∀j:J,∃lam:{i // i∈fullactiveGaleFiber g j}→K,
      (∀i,lam i≠0)∧(relationSpace D.R.V).map (restrictWord (fullactiveGaleFiber g j))=K∙lam):
    5≤Fintype.card J:=by
  classical
  choose lam hlam hline using hl
  exact fullactive_gale_partition_ge_five g hg (fun j=>
    VFullactiveGroup.ofGale (fullactiveGaleFiber_nonempty g hg j) (A j) (lam j) (hlam j) (hline j))

#print axioms fullactive_gale_partition_ge_five
#print axioms fullactive_actual_gale_fibres_ge_five
end M3TwoTriangle
