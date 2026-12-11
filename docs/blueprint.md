# Blueprint

The dependency graph of the statements that are not yet proved. Each node names the
statement, what it needs, and where the argument comes from. Update the node when a proof
merges.

## Twin primes

Proved. `Challenge.TwinPrimeCountBound` and `Challenge.BrunTheorem` have audit lines in
`Audit.lean`.

The argument is the Selberg sieve applied to the values `n (n + 2)` for `n < N`. The
Selberg bound itself, `SelbergSieve.selberg_bound_simple`, comes from the
PrimeNumberTheoremAnd project.

| Node | Statement | Proof |
|---|---|---|
| T1 | The number of roots of `a (a + 2)` modulo `d` is multiplicative in `d`. It is 1 for `d = 2` and 2 for an odd prime. | `LeanSieve/TwinPrimes/RootCount.lean` |
| T2 | The count of `n < N` with `d ∣ n (n + 2)` differs from `ρ(d) N / d` by at most `ρ(d)`. | `RootCount.lean`, `Sieve.lean` |
| T3 | The sieve `twinSieve`, and its sifted sum bounds the twin primes above `z`. | `Sieve.lean`, `Count.lean` |
| T4 | The Selberg sum is at least `(log z) ^ 2 / 64`. | `BoundingSum.lean` |
| T5 | The remainder sum is at most `z (1 + log z) ^ 6`. | `Sieve.lean` |
| T6 | `TwinPrimeCountBound`, with `z = N ^ (1 / 4)`. | `Count.lean` |
| T7 | `BrunTheorem`, by a sum over dyadic blocks. | `Brun.lean` |

Reference: Halberstam and Richert, *Sieve Methods*, Theorem 3.11 and its corollary for
twin primes.

## Later targets

These have no node list yet.

- The fundamental lemma of sieve theory.
- Brun–Titchmarsh with main term `(2 + ε) y / log y`.
