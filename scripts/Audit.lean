import TopologyViaLogic
import Lean

/-!
Audit of the axioms used by the library. Run it after `lake build`:

    lake env lean scripts/Audit.lean

It fails if a declaration depends on an axiom other than the three standard ones, in particular on
`sorryAx`.
-/

open Lean

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (c, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? c then
      if (`TopologyViaLogic).isPrefixOf env.header.moduleNames[idx.toNat]! then
        count := count + 1
        for a in ← Elab.Command.liftCoreM (collectAxioms c) do
          used := used.insert a
          unless allowed.contains a do
            logError m!"{c} depends on the axiom {a}"
  logInfo m!"{count} declarations checked; axioms used: {used.toList}"
