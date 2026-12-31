import Reed

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Reed).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No Reed declarations found"
  let mut seen : NameSet := {}
  while !names.isEmpty do
    let name := names.back!
    names := names.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError m!"Missing declaration {name}"
    if let .axiomInfo _ := info then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError m!"Unexpected axiom {name}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then names := names.push dep

#check Reed.chromatic
#check Reed.uniform
#check Reed.asymptotic
#check Reed.sharp
#check Reed.optimal

#print axioms Reed.reverse_bound
#print axioms Reed.conditional
#print axioms Reed.chromatic
#print axioms Reed.uniform
#print axioms Reed.asymptotic
#print axioms Reed.sharp
#print axioms Reed.optimal
