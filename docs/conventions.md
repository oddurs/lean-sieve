# Conventions

## Statements and proofs live apart

- A file in `Challenge/` defines statements as `Prop`s. It imports Mathlib and other
  `Challenge` files only. `scripts/task lint` enforces the import rule.
- A file in `LeanSieve/` proves statements. A proof of `Challenge.Foo` is a theorem
  `LeanSieve.foo : Challenge.Foo`.
- `Audit.lean` has one line `audit Challenge.Foo by LeanSieve.foo` for each proved
  statement. The line fails when the types differ or when the proof depends on an axiom
  other than `propext`, `Quot.sound` and `Classical.choice`.
- `scripts/task compare` judges each `audit` line a second time with `lake comparator`.
  So write each line as `audit Challenge.Foo by LeanSieve.foo`, at the start of a line.

## Rules for a statement

- Use Mathlib definitions. Define a new notion only when Mathlib has none, and define it
  in the `Challenge` file where a reader can see it.
- Give each new definition a check in `Audit.lean` that fails under the most likely
  misstatement: an off-by-one endpoint, a missing hypothesis, a swapped quantifier.
- State every hypothesis in the statement. A statement hides nothing in a structure field.
- A change to a statement is a change of meaning. Make that change in its own pull request,
  and say in the description what the old and new statements mean.

## Rules for a proof

- No `sorry`, no new `axiom`, no `native_decide`. The build fails on a warning, and the
  audit fails on an extra axiom.
- Take a constant as a parameter where a later result needs to choose the constant.
  Fix the number in the final statement, not in the lemmas.
- Build on `BoundingSieve` and `SelbergSieve` from Mathlib. Do not define a parallel sieve
  structure.
- A numerical fact that needs a long computation goes in its own file, so that the theory
  files stay fast to build.
- Say in the module docstring whose argument the proof follows.

## Lean style

- Each file is a module: `module`, then `public import` lines, then a docstring.
- Each file starts with the Apache-2.0 header that Mathlib uses.
- Follow the Mathlib naming and style guides. The Mathlib standard linters run on every
  build.

## Third-party files

`vendor/` holds unchanged copies of files from other projects. Each directory has a README
with the source, the commit and the licence. Do not edit a copied file.

## Before a claim of novelty

Search Mathlib, the PrimeNumberTheoremAnd project, the projects in
[prior-art.md](prior-art.md), GitHub code search and the literature first. Record in the
pull request what the search found, and add a new result to `prior-art.md`.

`scripts/prior-art <term> [<term> ...]` runs the GitHub code search for Lean files. It
prints the hits by repository and says which projects of `prior-art.md` are among them.
Give it each name that the result can have, in `snake_case` and in `CamelCase`. An empty
result is not a proof that no project has the result.
