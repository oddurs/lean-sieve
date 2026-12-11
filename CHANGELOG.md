# Changelog

This project follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- Statement files, proof files and the `audit` command.
- `BrunTitchmarshWithLevel`, proved and audited.
- Statements of `TwinPrimeCountBound` and `BrunTheorem`.
- Proofs of `TwinPrimeCountBound` and `BrunTheorem` by the Selberg sieve on `n (n + 2)`.
- A survey of sieve theory in other Lean projects, in `docs/prior-art.md`.
- Statements of Chen's theorem: `ChenTwinTheorem`, `ChenTwinCountBound` and
  `ChenGoldbachTheorem`. No proof yet.
- The beta sieve and the fundamental lemma from formal-papers, as unchanged copies in
  `vendor/formal-papers`.
- `FundamentalLemma`, proved from the copied beta sieve files and audited.
- Statement of `LinearSieve`, with an audit check that a pair `F`, `f` exists. No proof yet.
- The linear sieve functions `F` and `f`: existence, uniqueness and `f 4`.
- Chen's weighted sieve inequality.
- `scripts/check-blueprint`, run by `scripts/task lint`: the plan must agree with
  `Audit.lean`.
- `scripts/prior-art`: a search of GitHub for Lean files on a target.
- The numerical inequality of Chen's argument, with the constant at least `1 / 80`.
- The sieve for the numbers `p + 2`: remainder, dimension 1 and the size of the main term.
- A proof plan for `LinearSieve` in 14 nodes. Four are proved: the beta sieve inequalities
  for each `β ≥ 1`, the main term identity, the first boundary sum, and the monotonicity
  of `F` and `f`.
- `scripts/agent land`: rebase, wait for CI on the head commit, merge and clean up.
- `scripts/task compare`: `lake comparator` judges each audited proof against its statement.
- `scripts/task kernel:project`: a kernel replay of the project's declarations and of each
  declaration that they depend on.
- `scripts/check-blueprint` fails when a statement has no plan node.
- Audited statements for five proved nodes: `LinearSieveFunctions`, `LinearSieveMonotone`,
  `ChenWeightedInequality`, `ShiftedPrimeSieveExists` and `ChenConstantBound`.
- Linear sieve nodes L7 to L10, L12 and L13: the recursion on the largest prime, the
  partial summation, the weight `h`, the functions `f_n`, their series, and the limit
  that gives `γ`.
- The Bombieri–Vinogradov theorem of formal-papers, as unchanged copies in `vendor/`.
- The remainder sum of the sieve for the numbers `p + 2`.
- Chen's weighted and numerical inequalities with `y = N ^ (3 / 10)`.
- `scripts/task cheats`: CI requires that the comparator rejects each known audit cheat.
- `scripts/task audit:lines`: a check of each `audit` line that does not load the syntax
  of the proof files.
- `scripts/agent`: a scratch directory for each branch, `pr --body-file`, and
  `land <number>` from the primary checkout.

### Fixed

- A proof file could redefine the `audit` syntax, and `scripts/task check` then accepted a
  false audit line. `scripts/task compare` reads exported declarations and rejects it.
