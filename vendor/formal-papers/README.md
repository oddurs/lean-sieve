# Files from formal-papers

These files are copies from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit
`7308d778fb017668cbed66cd6ebb2cd693f6d181`. The files have no changes. The licence is
Apache-2.0, in [LICENSE](LICENSE). The authors are the Formal Papers Authors.

| File | Content |
|---|---|
| `PaperLib/NumberTheory/Sieve/Defs.lean` | `BoundingSieve.IsLowerMoebius`, `Finset.siftedSum` |
| `PaperLib/NumberTheory/Sieve/DualDensity.lean` | The dual density of a sieve |
| `PaperLib/NumberTheory/Sieve/BetaSieve.lean` | The beta sieve weights and the Buchstab identity |
| `PaperLib/NumberTheory/Sieve/BetaSieveLemma.lean` | `Nat.IsOneSidedSieveDimension`, the beta sieve bounds |
| `PaperLib/NumberTheory/Sieve/FundamentalLemma.lean` | The fundamental lemma of sieve theory |

## Why a copy

The five files import each other and Mathlib only. A Lake dependency on the source project
would clone that project and its three other dependencies in each CI run.

## Rules

- Do not edit a file in this directory. Make a change in the source project, or copy the
  declaration into `LeanSieve/` and change the copy.
- To update, copy the five files from one newer commit, change the commit in this file,
  and run `scripts/task check`.
- A statement that this project uses from these files must be read here. The source
  project says that its statements can differ from the mathematics that they name.
