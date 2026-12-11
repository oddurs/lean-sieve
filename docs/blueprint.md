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

## Chen's theorem

Target: `Challenge.ChenTwinCountBound`, then `Challenge.ChenTwinTheorem`, then
`Challenge.ChenGoldbachTheorem`.

The plan is the standard argument: Chen's weighted sieve inequality, the linear sieve for
the two sifted sums, and the switching step for the third sum. The nodes were written
before the sources were read again. Check each node against a source before you prove it.

Notation: `A = {p + 2 : p ≤ N}`, `z = N ^ (1 / 8)`, `y = N ^ (1 / 3)`, and `S(A, z)`
counts the members of `A` with no prime factor below `z`.

### Stage 1: the linear sieve

| Node | Statement | Needs |
|---|---|---|
| L1 | The functions `F` and `f`: continuous solutions of `(s F(s))' = f(s - 1)` and `(s f(s))' = F(s - 1)` with `F(s) = 2 e ^ γ / s` for `s ≤ 3` and `f(s) = 0` for `s ≤ 2`. Their values on `[1, 4]`, with `f(4) = e ^ γ log 3 / 2`. | Calculus in Mathlib |
| L2 | The beta sieve with `β = 2`: the weights are upper and lower Möbius weights with support below `D`. | The beta sieve weights of formal-papers |
| L3 | The theorem of Jurkat and Richert: for a sieve of dimension 1, `S ≤ X V(z) (F(s) + o(1)) + R` and `S ≥ X V(z) (f(s) - o(1)) - R`, with `s = log D / log z` and `R` the remainder sum to level `D`. | L1, L2, the fundamental lemma of formal-papers |

The statement of L3 goes in `Challenge/` in its own pull request, after a source is read.
atlas-lean states a form of L3 as the target `calzado_linear_sieve`.

### Stage 2: the three sums

| Node | Statement | Needs |
|---|---|---|
| C1 | The weighted inequality: the count of `p ≤ N` with `IsP2 (p + 2)` is at least `S(A, z) - (1 / 2) ∑ S(A_q, z) - (1 / 2) S(B, y) - O(N ^ (7 / 8))`. The sum is over the primes `z ≤ q < y`. `B` is the set of `p₁ p₂ p₃ - 2` with `z ≤ p₁ < y ≤ p₂ ≤ p₃` and `p₁ p₂ p₃ - 2 ≤ N`. | Elementary |
| C2 | The sieve for `A`: density `g(p) = 1 / (p - 1)` for odd `p`, `g(2) = 0`, dimension 1, and `V(z)` in terms of the twin prime constant and `log z`. | Mertens' theorem |
| C3 | The remainder sum for `A` to level `N ^ (1 / 2) / (log N) ^ B` is `O(N / (log N) ^ 3)`. | Bombieri–Vinogradov of formal-papers |
| C4 | Lower bound for `S(A, z)` with `f(4)`. | L3, C2, C3 |
| C5 | Upper bound for `∑ S(A_q, z)` with `F(4 - 8 u)`, where `q = N ^ u`. | L3, C2, C3 |
| C6 | The switching step: an upper bound for `S(B, y)` with `F`. The remainder sum for `B` needs a Bombieri–Vinogradov estimate for the products `p₁ p₂ p₃`. | L3, the large sieve of formal-papers |
| C7 | The numerical inequality: the main terms of C4, C5 and C6 leave a positive constant. | Interval arithmetic |
| C8 | `ChenTwinCountBound` | C1, C4, C5, C6, C7 |
| C9 | `ChenTwinTheorem` | C8 |

### Stage 3: the Goldbach form

`ChenGoldbachTheorem` repeats stage 2 for `A = {N - p : p < N, p ∤ N}`. The density and the
constant then depend on `N`, so each estimate of stage 2 must be uniform in `N`.

### Open questions

- formal-papers and this project use the same Lean and Mathlib versions. The way to use
  its files, a Lake dependency or a copy, is not chosen.
- C6 is the node with the highest risk. The estimate for the products `p₁ p₂ p₃` is not
  the Bombieri–Vinogradov theorem as formal-papers states it.

References: J. R. Chen, Sci. Sinica 16 (1973), 157–176. M. B. Nathanson, *Additive Number
Theory: The Classical Bases*, Chapters 9 and 10.

## Later targets

No target is chosen. The earlier candidates, the fundamental lemma and Brun–Titchmarsh with
main term `(2 + ε) y / log y`, are proved in other projects. See
[prior-art.md](prior-art.md) for the survey and for the results that the survey did not
find.
