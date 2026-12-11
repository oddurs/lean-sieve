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
