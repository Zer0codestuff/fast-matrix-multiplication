import SecantArithmetic

/- Start from the complete module tables to include private and generated names. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantArithmetic).isPrefixOf mod then
      roots := roots ++ data.constNames
  if roots.isEmpty then throwError "No project declarations found"
  let mut work := roots
  let mut seen : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError m!"Missing declaration {n}"
    if let .axiomInfo _ := info then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError m!"Unexpected axiom {n}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then work := work.push dep
  logInfo m!"Audited {roots.size} project declarations and their transitive dependencies."

#print axioms SecantArithmetic.projection_cover
#print axioms SecantArithmetic.computes_iff_formal
#print axioms SecantArithmetic.rankLE_iff_cp
#print axioms SecantArithmetic.mul_barrier
#print axioms SecantArithmetic.add_barrier
#print axioms SecantArithmetic.universal_secant_mul_lower
#print axioms SecantArithmetic.universal_secant_add_lower
