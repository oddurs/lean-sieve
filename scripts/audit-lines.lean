/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

import Lean

/-!
# The audit lines, checked outside the files of the project

`lean --run scripts/audit-lines.lean S₁ p₁ S₂ p₂ …` checks for each pair that the constant `pᵢ`
has the type `Sᵢ` and depends on no axiom other than the three permitted axioms.
`scripts/task audit:lines` reads the pairs from the text of `Audit.lean`.

The program then reads the plan, `docs/blueprint.md`. A row of a node table can end its Source
cell with a list of proofs, as in ``Proof: `LeanSieve.foo`, `LeanSieve.Bar.baz` ``. The program
checks that each name is a theorem of a module of `LeanSieve` and depends on no axiom other
than the three permitted axioms. It does not check the type: no program compares a theorem
with the description of its node. The arguments `--plan <path>`, before the pairs, name another
file. `scripts/check-blueprint` checks the form of the rows.

The `audit` command runs in a file that imports the proofs, so a proof file can replace the
syntax of the command, and it can write the table of axioms that the command reads. This
program imports `Lean` only. It reads the `.olean` files as data, and it follows each
constant to its axioms itself. So no syntax and no table of the project reaches it.

The program trusts each `.olean` file: it does not run the kernel. `scripts/task compare`
does that.
-/

open Lean

/-- The axioms a proof may depend on. -/
def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- What the walk from one proof found. -/
structure Found where
  /-- The constants that the walk has visited. -/
  seen : NameSet := {}
  /-- The axioms among them. -/
  axioms : Array Name := #[]
  /-- The constants that the kernel does not check: `unsafe` and `partial` ones. -/
  unchecked : Array Name := #[]
  /-- The names that no module declares. -/
  missing : Array Name := #[]

/-- Visits `name` and each constant that `name` depends on. -/
partial def walk (env : Environment) (name : Name) : StateM Found Unit := do
  if (← get).seen.contains name then return
  modify fun s => { s with seen := s.seen.insert name }
  match env.find? name with
  | none => modify fun s => { s with missing := s.missing.push name }
  | some info =>
    if info matches .axiomInfo _ then
      modify fun s => { s with axioms := s.axioms.push name }
    if info.isUnsafe || info.isPartial then
      modify fun s => { s with unchecked := s.unchecked.push name }
    for used in info.getUsedConstantsAsSet do
      walk env used

/-- Follows `proof` to its axioms. Returns the reasons to reject what the walk found. -/
def walkReasons (env : Environment) (proof : Name) : Array String := Id.run do
  let mut out := #[]
  let (_, found) := (walk env proof).run {}
  let extra := found.axioms.filter (!permittedAxioms.contains ·)
  unless extra.isEmpty do
    out := out.push s!"{proof} depends on axioms that are not permitted: {extra}"
  unless found.unchecked.isEmpty do
    out := out.push s!"{proof} depends on unsafe or partial constants: {found.unchecked}"
  unless found.missing.isEmpty do
    out := out.push s!"{proof} depends on names that no module declares: {found.missing}"
  return out

/-- Checks one audit line. Returns the reasons to reject it. -/
def reasons (env : Environment) (statement proof : Name) : Array String := Id.run do
  let some info := env.find? proof
    | return #[s!"no module of the project declares {proof}"]
  if (env.find? statement).isNone then
    return #[s!"no module of the project declares {statement}"]
  let mut out := #[]
  -- The type must be the statement itself. A type that only unfolds to the statement
  -- would need the elaborator, and the elaborator is what a proof file can change.
  unless info.type == .const statement [] do
    out := out.push s!"{proof} has the type {info.type}, not {statement}"
  return out ++ walkReasons env proof

/-- Checks one proof that a row of the plan names. Returns the reasons to reject it. -/
def planReasons (env : Environment) (proof : Name) : Array String := Id.run do
  let some info := env.find? proof
    | return #[s!"no module of the project declares {proof}"]
  let mut out := #[]
  -- A definition, an axiom or a constructor is no proof of a node.
  unless info matches .thmInfo _ do
    out := out.push s!"{proof} is not a theorem"
  -- A theorem of Mathlib is no evidence that this project proved a node.
  let module := (env.getModuleIdxFor? proof).bind (env.header.moduleNames[·.toNat]?)
  unless module.any (`LeanSieve).isPrefixOf do
    out := out.push s!"{proof} is not in a module of LeanSieve"
  return out ++ walkReasons env proof

/-- A row of a node table that needs a check: the id of the node and the proofs that the
row names. `proved` says that the row has the state `proved` and no statement. -/
structure PlanRow where
  id : String
  proved : Bool
  proofs : List String

/-- Removes the spaces and the backticks at the two ends of `s`. -/
def trimCell (s : String) : String :=
  (s.toList.dropWhile (fun c => c.isWhitespace || c == '`')).reverse.dropWhile
    (fun c => c.isWhitespace || c == '`') |>.reverse |> String.ofList

/-- Reads the rows of the node tables. The rules are the rules of `scripts/check-blueprint`:
a row starts with `|` and has six cells, and the list of proofs is the text after `Proof:`
to the end of the Source cell, with commas between the names. -/
def planRows (text : String) : Array PlanRow := Id.run do
  let mut out := #[]
  for line in text.splitOn "\n" do
    unless line.startsWith "|" do continue
    let [_, id, state, statement, _, _, source, _] := (line.splitOn "|").map trimCell | continue
    let proofs := match source.splitOn "Proof:" with
      | _ :: list :: _ => (list.splitOn ",").map trimCell
      | _ => []
    out := out.push { id, proved := state == "proved" && statement.isEmpty, proofs }
  return out

/-- Checks each pair of a statement and a proof in `args`. -/
public def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Challenge }, { module := `LeanSieve }] {}
  let (plan, args) := match args with
    | "--plan" :: path :: tail => (path, tail)
    | _ => ("docs/blueprint.md", args)
  let mut rest := args
  let mut failures := 0
  let mut lines := 0
  repeat
    match rest with
    | statement :: proof :: tail =>
      rest := tail
      lines := lines + 1
      let why := reasons env statement.toName proof.toName
      if why.isEmpty then
        IO.println s!"audit:lines: ok: {proof} : {statement}"
      else
        failures := failures + 1
        for reason in why do
          IO.eprintln s!"audit:lines: error: {reason}"
    | [_] =>
      IO.eprintln "audit:lines: error: the last statement has no proof"
      return 1
    | [] => break
  if lines == 0 then
    IO.eprintln "audit:lines: error: no audit line was given"
    return 1
  if failures > 0 then
    IO.eprintln s!"audit:lines: {failures} of {lines} audit line(s) rejected"
    return 1
  -- The plan is text, so no file of the project can change how this program reads it.
  let mut rejected := 0
  let mut checked := 0
  let mut nodes := 0
  for row in planRows (← IO.FS.readFile plan) do
    if row.proved && row.proofs.isEmpty then
      rejected := rejected + 1
      IO.eprintln s!"audit:lines: error: {plan}: {row.id} is proved, and it names no statement \
        and no proof"
    unless row.proofs.isEmpty do nodes := nodes + 1
    for proof in row.proofs do
      checked := checked + 1
      let why := planReasons env proof.toName
      unless why.isEmpty do rejected := rejected + 1
      for reason in why do
        IO.eprintln s!"audit:lines: error: {plan}: {row.id}: {reason}"
  if rejected > 0 then
    IO.eprintln s!"audit:lines: {rejected} proof(s) of {plan} rejected"
    return 1
  IO.println s!"audit:lines: ok: {plan} names {checked} proof(s) for {nodes} node(s). Each \
    is a theorem of LeanSieve with permitted axioms only"
  return 0
