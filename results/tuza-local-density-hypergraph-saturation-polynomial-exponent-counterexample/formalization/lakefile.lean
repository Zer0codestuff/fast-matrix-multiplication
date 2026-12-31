import Lake
open Lake DSL
package tuza_local_density where
  version := v!"1.0.0"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04"
@[default_target]
lean_lib Frontier where
  roots := #[`Pattern, `Saturation, `Support, `TupleCount, `Frontier]
