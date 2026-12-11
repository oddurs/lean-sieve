/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public meta import Lean

/-!
# The audit command

`audit S by t` succeeds only when `t` is a proof of the statement `S` and `t` depends on no
axiom other than the three that Lean and Mathlib use everywhere.
-/

public meta section

open Lean Elab Command

/-- The axioms a proof may depend on. -/
def Audit.permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- `audit S by t` checks that `t : S` and that `t` uses permitted axioms only. -/
elab "audit " stmt:ident " by " proof:ident : command => do
  elabCommand (← `(example : $stmt := $proof))
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo proof
  let used ← liftCoreM <| collectAxioms name
  let extra := used.filter (!Audit.permittedAxioms.contains ·)
  unless extra.isEmpty do
    throwError "{name} depends on axioms that are not permitted: {extra}"
