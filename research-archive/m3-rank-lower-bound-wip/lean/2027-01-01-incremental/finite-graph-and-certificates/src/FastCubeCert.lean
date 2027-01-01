import BFastGraphEngine
import CubicMatchPruned
import CubicResidualOrbit
namespace M3Graph
inductive FastCubeEntry where
  | keep (g:Graph)
  | reject (p:FastAtomEntry)
def FastCubeEntry.graph :FastCubeEntry→Graph
  | .keep g=>g
  | .reject p=>p.g
def cubeSurvivorKeys :List Nat:=[25159991,62609323]
def FastCubeEntry.check :FastCubeEntry→Bool
  | .keep g=>cubeSurvivorKeys.contains (g.key ns333)
  | .reject p=>FastAtomEntry.check ns333 p

theorem FastCubeEntry.cover (p:FastCubeEntry) (h:p.check=true) (ha:acceptKey ns333 (p.graph.key ns333)=true):p.graph.key ns333∈cubeSurvivorKeys:=by
  cases p with
  | keep g=>exact List.contains_iff_mem.mp h
  | reject p=>
    have he:=FastAtomEntry.rejected ns333 p h
    change acceptKey ns333 (p.g.key ns333)=true at ha
    rw [he] at ha
    contradiction

theorem fast_cube_block_cover (A:List Nat) (Bs:List (List Nat)) (W:List FastCubeEntry)
    (he:W.map FastCubeEntry.graph=cubicFastBlock A Bs) (hc:W.all FastCubeEntry.check=true):
    ∀g∈cubicFastBlock A Bs,acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  intro g hg ha
  rw [←he] at hg
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hg
  exact p.cover (List.all_eq_true.mp hc p hp) ha

theorem cubeSurvivorKeys_orbit (k:Nat) (hk:k∈cubeSurvivorKeys):k∈orbitKeys ns333 old333:=by
  simp [cubeSurvivorKeys] at hk
  rcases hk with rfl|rfl
  · exact cubicOrbit0
  · exact cubicOrbit1
end M3Graph
#print axioms M3Graph.fast_cube_block_cover
