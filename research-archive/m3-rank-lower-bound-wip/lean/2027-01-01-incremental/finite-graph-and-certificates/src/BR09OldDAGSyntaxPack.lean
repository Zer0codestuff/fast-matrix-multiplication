import BR09OldDataCorePack
import BR09OldDAGGenericSyntaxPack


/- SOURCE R09OldDAGSyntax.lean -/
namespace M3Graph.R09
open M3MixedLaurent
abbrev oldDAGSource := oldDAGSourceG stage0
abbrev oldDAGTargetCell := oldDAGTargetCellG stage50
abbrev oldDAGCheck := oldDAGCheckG stage0 stage50
end M3Graph.R09
