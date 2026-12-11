# Blueprint

The dependency graph of the statements that are not yet proved. Each node names the
statement, what it needs, and where the argument comes from. Update the node when a proof
merges.

## Twin primes

Target: `Challenge.TwinPrimeCountBound`, then `Challenge.BrunTheorem`.

The argument is the Selberg sieve applied to the values `n (n + 2)` for `1 ≤ n ≤ N`.
The Selberg bound itself, `SelbergSieve.selberg_bound_simple`, is already proved in the
PrimeNumberTheoremAnd project.

| Node | Statement | Needs |
|---|---|---|
| T1 | The number of roots of `a (a + 2)` in `ZMod d` is multiplicative in `d`. It is 1 for `d = 2` and 2 for an odd prime. | Chinese remainder theorem in Mathlib |
| T2 | For squarefree `d`, the count of `n ≤ N` with `d ∣ n (n + 2)` differs from `ρ(d) N / d` by at most `ρ(d)`, where `ρ(d)` is the root count of T1. | T1 |
| T3 | The sieve: support `{n (n + 2)}`, density `ν(d) = ρ(d) / d`, and its sifted sum bounds the twin primes in `(z, N]`. | T2 |
| T4 | The Selberg sum for this sieve is at least `c (log z) ^ 2`. | `selbergBoundingSum_ge_sum_div` from PrimeNumberTheoremAnd; a lower bound for `∑ τ(m) / m` |
| T5 | The remainder sum is at most `z (1 + log z) ^ 6` up to a constant. | T2; a bound for `∑ 6 ^ ω(d)` over `d ≤ z` |
| T6 | `TwinPrimeCountBound`, with `z` a fixed power of `N`. | T3, T4, T5 |
| T7 | `BrunTheorem`, by a sum over dyadic blocks. | T6 |

Reference: Halberstam and Richert, *Sieve Methods*, Theorem 3.11 and its corollary for
twin primes.

## Later targets

These have no node list yet.

- The fundamental lemma of sieve theory.
- Brun–Titchmarsh with main term `(2 + ε) y / log y`.
