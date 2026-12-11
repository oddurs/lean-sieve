# lean-sieve

[![CI](https://github.com/oddurs/lean-sieve/actions/workflows/ci.yml/badge.svg)](https://github.com/oddurs/lean-sieve/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

Sieve theory in Lean 4, with every result checked against a statement that you can read
without reading the proof.

## Why

A Lean proof shows that a formal statement is true. A Lean proof does not show that the
formal statement says what the paper says. This project keeps the two questions apart:

- `Challenge/` holds statements only. Each file imports Mathlib and nothing else.
- `LeanSieve/` holds the proofs.
- `Audit.lean` checks each proof against its statement, and rejects a proof that depends
  on any axiom other than `propext`, `Quot.sound` and `Classical.choice`.

To trust a result, read its statement in `Challenge/` and run `scripts/task test`.

## Status

| Statement | File | State |
|---|---|---|
| `BrunTitchmarshWithLevel`: primes in `[x, x + y]` number at most `2y / log z + 6z(1 + log z)³` | `Challenge/BrunTitchmarsh.lean` | Proved and audited |
| `TwinPrimeCountBound`: twin primes up to `N` number `O(N / (log N)²)` | `Challenge/TwinPrimes.lean` | Proved and audited |
| `BrunTheorem`: the reciprocals of the twin primes have a convergent sum | `Challenge/TwinPrimes.lean` | Proved and audited |
| `FundamentalLemma`: the fundamental lemma of sieve theory with explicit constants | `Challenge/FundamentalLemma.lean` | Proved and audited |
| `LinearSieveFunctions`: the functions `F` and `f` exist, are unique, and `f` has its closed form on `[2, 4]` | `Challenge/LinearSieveFunctions.lean` | Proved and audited |
| `LinearSieveMonotone`: `F` decreases, `f` increases and `0 ≤ f < F` | `Challenge/LinearSieveFunctions.lean` | Proved and audited |
| `ChenWeightedInequality`: Chen's weighted sieve inequality | `Challenge/ChenSieve.lean` | Proved and audited |
| `ShiftedPrimeSieveExists`: the sieve for the numbers `p + 2`, with its remainder, dimension and main term | `Challenge/ChenSieve.lean` | Proved and audited |
| `ChenConstantBound`: the constant of Chen's argument is at least `1 / 80` | `Challenge/ChenSieve.lean` | Proved and audited |
| `LinearSieve`: the linear sieve of Jurkat and Richert with the functions `F` and `f` | `Challenge/LinearSieve.lean` | Stated, not proved |
| `ChenTwinTheorem`: infinitely many primes `p` have `p + 2` a prime or a product of two primes | `Challenge/Chen.lean` | Stated, not proved |
| `ChenTwinCountBound`: such primes up to `N` number at least `c N / (log N)²` | `Challenge/Chen.lean` | Stated, not proved |
| `ChenGoldbachTheorem`: each large even number is a prime plus a prime or a product of two primes | `Challenge/Chen.lean` | Stated, not proved |

The twin prime proofs apply the Selberg sieve to the values `n (n + 2)`. The explicit form is
`LeanSieve.TwinPrimes.card_twin_le`: the twin primes below `N` number at most
`z + 64 N / (log z)² + z (1 + log z)⁶` for each `z > 1`.

None of the nine proved statements is claimed as new in Lean. Brun's theorem and the twin prime bound
are also in [atlas-lean](https://github.com/facebookresearch/atlas-lean) and
[goldbach-lean](https://github.com/sthubbar/goldbach-lean). The proof of `FundamentalLemma`
uses the beta sieve of [formal-papers](https://github.com/google-deepmind/formal-papers),
copied in `vendor/formal-papers`. This repository adds the Mathlib-only statements and the
audit.

These parts of the plan for Chen's theorem are proved and have no statement of their own:

- the beta sieve inequalities for each `β ≥ 1`, the identity for the main term and the
  recursion on the largest prime (`LeanSieve/LinearSieve/BetaSieve.lean`, `Recursion.lean`);
- the analytic steps of the linear sieve: the partial summation, the weight `h`, the
  functions `f_n` and their series (`LeanSieve/LinearSieve/`);
- the remainder sum of the sieve for the numbers `p + 2`, from the Bombieri–Vinogradov
  theorem (`LeanSieve/Chen/RemainderSum.lean`);
- Chen's inequalities with `y = N ^ (3 / 10)`, which give the constant `1 / 25`
  (`LeanSieve/Chen/WeightedExtended.lean`, `ConstantExtended.lean`).

`scripts/task compare` judges each audited proof against its statement with
`lake comparator`. A proof file cannot change that verdict.

[docs/blueprint.md](docs/blueprint.md) gives the proof plan for the statements that are not
yet proved. [docs/prior-art.md](docs/prior-art.md) records what other Lean projects prove in
sieve theory.

The proof of `BrunTitchmarshWithLevel` is Arend Mellendijk's Selberg sieve from the
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project.
This repository restates that result against a Mathlib-only statement and audits it.

## Install

You need [elan](https://github.com/leanprover/elan), git, and the GitHub CLI `gh` for the
pull request workflow.

```sh
git clone https://github.com/oddurs/lean-sieve.git
cd lean-sieve
scripts/setup
```

`scripts/setup` wires the git hooks and downloads the prebuilt Mathlib. The download is
about 5 GB on disk.

## Quickstart

```sh
scripts/task check
```

That command builds every file with warnings as errors, and runs the audit.

To use a result in your own project, add this repository to your `lakefile.toml` and
import `LeanSieve`:

```lean
import LeanSieve

example : Challenge.BrunTitchmarshWithLevel := LeanSieve.brunTitchmarshWithLevel
```

## Development

All work happens on a branch in its own worktree and reaches `main` through a pull request.
`scripts/agent` runs that workflow:

```sh
scripts/agent doctor
scripts/agent start feat/brun-theorem
```

[CONTRIBUTING.md](CONTRIBUTING.md) gives the full workflow, and
[docs/conventions.md](docs/conventions.md) gives the rules for statements and proofs.

## License

[Apache-2.0](LICENSE), the license of Mathlib.
