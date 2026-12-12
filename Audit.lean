import Lean
import Solution

open Lean

/- Executed only after building the library. Check every local constant,
   including private helper lemmas and compiler-generated declarations. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut thms := 0
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Spike).isPrefixOf m || (`Solution).isPrefixOf m then
      modules := modules + 1
      IO.println s!"MODULE {m} ({data.constants.size})"
      for ci in data.constants do
        total := total + 1
        if ci.isUnsafe || ci.isPartial then
          -- The compiler emits this companion for recursive functions.
          -- Safe proofs cannot depend on these executable companions.
          unless ci.name.getString! == "_unsafe_rec" do
            throwError "unexpected unsafe declaration {ci.name}"
          IO.println s!"COMPILER COMPANION {ci.name}"
        if ci matches .axiomInfo _ then throwError "local axiom {ci.name}"
        if ci matches .thmInfo _ then thms := thms + 1
        let axs ← collectAxioms ci.name
        for ax in axs do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {ci.name}"
        IO.println s!"{ci.name}  {axs.toList}"
  IO.println s!"PASS {modules} modules, {total} constants, {thms} theorem declarations including generated ones"
