/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

import Lean

/-!
# The constants of the given modules

`lean --run scripts/project-constants.lean M₁ M₂ …` prints the name of each constant that one
of the modules `Mᵢ` declares, one name on each line. `scripts/task kernel` gives the names to
`leanexport`, which exports them with all that they depend on.

The program reads the `.olean` files and runs no code of the project.
-/

open Lean

/-- Prints the constants that the modules in `args` declare. -/
public def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules := args.toArray.map String.toName
  let env ← importModules (modules.map ({ module := · })) {}
  let mut wanted : Std.HashSet ModuleIdx := {}
  for module in modules do
    match env.getModuleIdx? module with
    | some idx => wanted := wanted.insert idx
    | none =>
      IO.eprintln s!"project-constants: error: the module {module} is not in the environment"
      return 1
  let out ← IO.getStdout
  for (name, _) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      if wanted.contains idx then
        out.putStrLn (name.toString (escape := true))
  return 0
