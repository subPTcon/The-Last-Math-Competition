import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Optional post-build audit. Run with `lake env lean --run Verify.lean`.
This executable is separate from the proof. The replay environment starts
with only the external dependencies, with no Apollonian or Main imports.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {}
  let mods := [`Apollonian.Process, `Apollonian.Tree, `Apollonian.Block,
    `Apollonian.Network, `Apollonian.Counts, `Apollonian.Minimum,
    `Apollonian.Form, `Apollonian.Normalized, `Apollonian.Trial,
    `Apollonian.Estimate, `Apollonian.Limit, `Apollonian.Faces,
    `Apollonian.Watch, `Apollonian.Stage, `Apollonian.Schedule,
    `Apollonian.Ratio, `Apollonian.Terminal, `Apollonian.Decay,
    `Apollonian.Average, `Apollonian.History, `Apollonian.Uniform,
    `Apollonian.FiniteLaw, `Apollonian.AlmostSure, `Apollonian.Distribution,
    `Apollonian.Fan, `Apollonian.Hubs, `Apollonian.Sharp,
    `Main]
  for m in env.header.moduleNames do
    if (`Apollonian).isPrefixOf m && !mods.contains m then
      throw <| IO.userError s!"Missing proof module in audit list: {m}"
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut codegen := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    let data := env.header.moduleData[idx]!
    for imp in data.imports do
      unless mods.contains imp.module || deps.any (·.module == imp.module) do
        deps := deps.push imp
    let mut names := #[]
    for ci in data.constants do
      if ci.isPartial then throw <| IO.userError s!"Partial declaration {ci.name}"
      -- Only internal compiler stages, lifted functions and specializations
      -- can occur outside the safe constants replayed by Environment.replay.
      if ci.isUnsafe then
        let generated := match ci.name with
          | .str _ s => s.startsWith "_cstage" || s.startsWith "_spec_" || s.startsWith "_elambda_"
          | _ => false
        unless generated && ci.name.isInternal do
          throw <| IO.userError s!"Unexpected executable declaration {ci.name}"
        codegen := codegen + 1
      else
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected assumption {ci.name}"
        if decls.contains ci.name then throw <| IO.userError s!"Duplicate declaration {ci.name}"
        decls := decls.insert ci.name ci
        names := names.push ci.name
    if names.isEmpty then throw <| IO.userError s!"Empty module {m}"
    let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
    for a in s.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throw <| IO.userError s!"Unexpected dependency of {m} on {a}"
    IO.println s!"{m}: {names.size} declarations, dependencies {s.axioms}"
  let base ← importModules deps {}
  for m in mods do
    if (base.getModuleIdx? m).isSome then
      throw <| IO.userError s!"Unexpected import {m} in base environment"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"Declaration already imported: {name}"
  let checked ← base.replay decls
  for (name, _) in decls do
    unless checked.contains name do throw <| IO.userError s!"Missing declaration {name}"
  unless checked.contains `TLMC.P00000001677.main do
    throw <| IO.userError "Missing main theorem"
  IO.println s!"Kernel replay passed for {decls.size} declarations in {mods.length} modules."
  IO.println s!"Compiler runtime artifacts outside the proof: {codegen}."
