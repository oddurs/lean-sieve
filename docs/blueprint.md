# Blueprint

The dependency graph of the statements. Each row of a node table is one node. The tables
are the only record of the state of a node. `scripts/check-blueprint` reads them and
compares them with `Audit.lean`. `scripts/task lint` runs the check.

## Format of a node table

Each node table has these six columns, in this order. A cell cannot contain the character
`|`. Each line that starts with `|` in this file must be a line of a node table.

- **Node**: the id, one capital letter and a number. Each id occurs once.
- **State**: `proved` when the proof is merged. `stated` when the statement is in
  `Challenge/` and the proof is absent. `planned` when no statement is in `Challenge/` and
  the proof is absent.
- **Statement**: the name of the statement in `Challenge/`, without the namespace. The
  cell is empty for a node that has no statement of its own.
- **Needs**: the ids of the nodes that the proof uses, with commas between them.
- **Description**: what the node says.
- **Source**: the file of the proof, or what the node needs from outside the plan. The cell
  of a `proved` node can end with a list of proofs: the word `Proof:`, then the full names of
  theorems of `LeanSieve` between backticks, with commas between them. The list ends the cell.

## Evidence for a proved node

A `proved` node has one of two kinds of evidence, or both.

- An **audited** node names a statement. `Audit.lean` has the line
  `audit Challenge.<Statement> by <proof>`. `scripts/task audit:lines` and
  `scripts/task compare` check that the proof has the statement as its type and depends on
  the three permitted axioms only. A reader checks the node against the statement in
  `Challenge/`, and needs no proof file. A reviewer who did not write the statement follows
  [statement-review.md](statement-review.md).
- A **checked** node names no statement. Its Source cell has a list of proofs.
  `scripts/task audit:lines` checks that each name is a theorem of a module of `LeanSieve`
  and depends on the three permitted axioms only. The check does not read the type of a
  theorem. So it does not guarantee that the theorems say what the Description cell says.
  No reviewer compared the two. `scripts/task compare` does not judge these theorems.

An audited node can also have a list of proofs, for the part of its description that the
statement does not cover. That part is checked, not audited.

The check enforces these rules:

- A `proved` node with a statement has an `audit` line in `Audit.lean`. Each `audit` line
  has a `proved` node.
- A `proved` node names a statement or a list of proofs. No other node has a list of proofs.
- A `proved` node needs `proved` nodes only.
- A `stated` node names a statement. A `planned` node names none.
- Each statement that a node names is a definition in `Challenge/`. One node names it.
- Each statement in `Challenge/` has a node. A statement is a line `def Name : Prop`. A
  definition with an argument, such as `def IsP2 (n : ℕ) : Prop`, is not a statement.

When a proof merges, change the state of its node in the same pull request.

## Brun–Titchmarsh

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| B1 | proved | `BrunTitchmarshWithLevel` | | The Brun–Titchmarsh bound with the sieve level `z` as a parameter. The proof restates `BrunTitchmarsh.primesBetween_le` of the PrimeNumberTheoremAnd project. | `LeanSieve/BrunTitchmarsh.lean` |

## Twin primes

The argument is the Selberg sieve applied to the values `n (n + 2)` for `n < N`. The
Selberg bound itself, `SelbergSieve.selberg_bound_simple`, comes from the
PrimeNumberTheoremAnd project. The proof files are in `LeanSieve/TwinPrimes/`.

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| T1 | proved | | | The number of roots of `a (a + 2)` modulo `d` is multiplicative in `d`. It is 1 for `d = 2` and 2 for an odd prime. | `RootCount.lean` Proof: `LeanSieve.TwinPrimes.rootCount_mul`, `LeanSieve.TwinPrimes.rootCount_two`, `LeanSieve.TwinPrimes.rootCount_prime` |
| T2 | proved | | T1 | The count of `n < N` with `d ∣ n (n + 2)` differs from `ρ(d) N / d` by at most `ρ(d)`. | `RootCount.lean`, `Sieve.lean` Proof: `LeanSieve.TwinPrimes.abs_count_sub_le`, `LeanSieve.TwinPrimes.multSum_eq` |
| T3 | proved | | T2 | The sieve `twinSieve`, and its sifted sum bounds the twin primes above `z`. | `Sieve.lean`, `Count.lean` Proof: `LeanSieve.TwinPrimes.card_twin_le_siftedSum` |
| T4 | proved | | T1, T3 | The Selberg sum is at least `(log z) ^ 2 / 64`. | `BoundingSum.lean` Proof: `LeanSieve.TwinPrimes.selbergBoundingSum_ge` |
| T5 | proved | | T2, T3 | The remainder sum is at most `z (1 + log z) ^ 6`. | `Sieve.lean` Proof: `LeanSieve.TwinPrimes.rem_sum_le` |
| T6 | proved | `TwinPrimeCountBound` | T3, T4, T5 | The bound for the count of twin primes, with `z = N ^ (1 / 4)`. | `Count.lean` |
| T7 | proved | `BrunTheorem` | T6 | Brun's theorem, by a sum over dyadic blocks. | `Brun.lean` |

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

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| L0 | proved | `FundamentalLemma` | | The fundamental lemma: for a sieve of dimension `κ` and `s = log D / log z ≥ 9 κ + 1`, the sifted sum is `X V (1 ± exp (9 κ - s) K ^ 10)` up to the remainder sum below `D`. | `LeanSieve/FundamentalLemma.lean`, from the beta sieve bounds in `vendor/formal-papers` |
| L1 | proved | `LinearSieveFunctions` | | The functions `F` and `f`: continuous solutions of `(s F(s))' = f(s - 1)` and `(s f(s))' = F(s - 1)` with `F(s) = 2 e ^ γ / s` for `s ≤ 3` and `f(s) = 0` for `s ≤ 2`. The pair exists and is unique. `f(s) = 2 e ^ γ log (s - 1) / s` on `[2, 4]`, so `f(4) = e ^ γ log 3 / 2`. The bounds `F ≥ 1 ≥ f` are not proved. | `LeanSieve/LinearSieve/Functions.lean` |
| L2 | proved | | | The beta sieve with a parameter `β ≥ 1`, so with `β = 2`. For `1 < D`: `S ≤ X ∑ λ⁺ d * g d + R` and, when all primes of `P` are below `D`, `S ≥ X ∑ λ⁻ d * g d - R`. The weights are `μ d` or 0, and `R` is the sum of the remainders with `d < D`. | `LeanSieve/LinearSieve/BetaSieve.lean`, from the beta sieve weights of formal-papers Proof: `LeanSieve.LinearSieve.siftedSum_le_betaSieve`, `LeanSieve.LinearSieve.betaSieve_le_siftedSum` |
| L3 | stated | `LinearSieve` | L0, L1, L2, L6, L16, L17 | The linear sieve of Jurkat and Richert, in the form of Rosser and Iwaniec: for a sieve of dimension 1, `S ≤ X V (F(s) + C (log D) ^ (-1 / 6)) + R` for `s ≥ 1` and `S ≥ X V (f(s) - C (log D) ^ (-1 / 6)) - R` for `s ≥ 2`, with `s = log D / log z` and `R` the remainder sum to level `D`. The proof takes `D = D₁ D₂` with `D₁ = D ^ δ`, `δ = (log D) ^ (-1 / 6)`, and `w` with `log w = (log D) ^ (5 / 6) / log log D`. L17 sifts the primes below `w` to level `D₁`. L16 sifts the primes from `w` to `z` to level `D₂` with `ε = L / log w`. The change from `log D₂ / log z` to `s` costs `O(δ)`, by L6 and the equations of the pair. For `z < w` and for a bounded `D` the statement follows from L0, `f ≤ 1 ≤ F` and `0 ≤ S`. For `D₂ < z` the upper bound uses the sieve with the primes below `D₂`, and for `D₂ < z ^ 2` the lower bound is at most zero. | *Opera de Cribro*, Theorem 11.12, as Heath-Brown and Li quote it in arXiv:1504.00533. The reduction to L16 and L17 was written for this plan. |
| L4 | proved | | | The main term identity for each `β`: `∑ λ± d * g d - V = ± ∑ m, T (m)`. The boundary sum `T (m)` is over the primes `p` of `P` and the divisors `a` of the product of the larger primes of `P`, with `m` prime factors, such that `a` is a beta sieve divisor of the active parity and `a p ^ (β + 1) ≥ D`. The term is `g p * V (p) * g a`. `T (m)` is nonnegative. It is zero when `m` has the wrong parity. In the source, `T (n - 1)` is `T_n (D, z)`. | `LeanSieve/LinearSieve/BetaSieve.lean`. BJS, Section 2.4, proof of the proposition on `G (z, λ±)` Proof: `LeanSieve.LinearSieve.sum_betaSieveWeight_mul_sub_prod`, `LeanSieve.LinearSieve.boundarySum_nonneg`, `LeanSieve.LinearSieve.boundarySum_eq_zero_of_odd`, `LeanSieve.LinearSieve.boundarySum_eq_zero_of_even` |
| L5 | proved | | L4 | The first boundary sum of the upper sieve: `T_1 (D, z) = V (D ^ (1 / (β + 1))) - V (z)`. The first product is over the primes `q` of `P` with `q ^ (β + 1) < D`. | `LeanSieve/LinearSieve/BetaSieve.lean`. BJS, Section 2.4, case `n = 1` of the lemma on `T_n (D, z)` Proof: `LeanSieve.LinearSieve.boundarySum_true_zero` |
| L6 | proved | `LinearSieveMonotone` | L1 | For a linear sieve pair: `s (s - 1) (F - f)(s)` is the integral of `x (F - f)(x)` over `[s - 1, s]` for `s ≥ 2`. So `f < F` on `(0, ∞)`, `F` is antitone, `f` is monotone, and `0 ≤ f`. | `LeanSieve/LinearSieve/Monotone.lean`. The inner product method with the adjoint function `s - 1`. No text was read for this proof. |
| L7 | proved |  | L4 | The recursion on the largest prime, for each `β` and each `m`: `boundarySum upper P g D β (m + 1)` is the sum of `g r * boundarySum (!upper) P_r g (D / r) β m` over the primes `r` of `P`. `P_r` is the product of the primes of `P` below `r`. For the upper sieve the sum has the primes with `r ^ (β + 1) < D` only. With `β = 2` this is `T_n (D, z) = ∑ g p * T_(n-1) (D / p, p)` for `n ≥ 2`. | `LeanSieve/LinearSieve/Recursion.lean`. BJS, Section 2.4, definition of `T_n (D, z)`. The recursion is not written there. The proof was written for this plan. Proof: `LeanSieve.LinearSieve.boundarySum_succ` |
| L8 | proved | `SievePartialSummation` |  | Partial summation with a hypothesis on one side. Let `S` be a finite set of numbers in `[a, z)` with `1 < a`. Let `V (u)` be the product of `1 - g q` over the `q` of `S` below `u`. Let `g q ≤ 1` and `V (u) ≤ K V (z) log z / log u` for `a ≤ u ≤ z`. Let `φ` be nonnegative and increasing on `[a, z]`. Then the sum of `g p * V (p) * φ p` over `S` is at most `V (z) ((K - 1) φ z + K ∫ φ u * log z / (u (log u) ^ 2))`, with the integral over `a ≤ u ≤ z`. For `φ u = Φ (log D / log u - 1)` with `Φ` continuous, antitone and nonnegative, the bound is `V (z) ((K - 1) Φ (s - 1) + (K / s) ∫ Φ (t - 1))`, with the integral over `s ≤ t ≤ log D / log a`. | `LeanSieve/LinearSieve/PartialSummation.lean`. BJS, Section 2.4, the display after the reference to Lemma 9.8 of Nathanson. The proof by induction on the largest member of `S` was written for this plan. |
| L9 | proved | `LinearSieveWeight` |  | The weight `h`: `h s = exp (-2)` for `s ≤ 2`, `exp (-s)` on `[2, 3]`, `3 exp (-s) / s` for `s ≥ 3`. With `H s` the integral of `h (t - 1)` over `t > s` and `α = exp 2 * H 2 / 2`: `H s ≤ α s h s` for `s ≥ 2`, `H 3 ≤ α s h s` for `1 ≤ s ≤ 3`, and `0.96 < α < 0.961`. Also `h (s - 1) ≤ (4 e / 3) h s` for `s ≥ 2`. | `LeanSieve/LinearSieve/Weight.lean`. BJS, Section 2.3, both lemmas, with the one constant `α`. |
| L10 | proved | `LinearSieveIterates` | L9 | The functions `f_n` as `sieveIter n`, for `n ≥ 1`: `s f_1 (s) = 3 - s` on `(0, 3]` and `f_1 = 0` above 3. For `n ≥ 2`, `s f_n (s)` is the integral of `f_(n-1) (t - 1)` over `t > max (s, c)` with `c = 2` for even `n` and `c = 3` for odd `n`. Each `f_n` is continuous, nonnegative and antitone on `(0, ∞)`. `f_n ≤ 2 e ^ 2 α ^ (n - 1) h` for odd `n` and `s ≥ 1`, and for even `n` and `s ≥ 2`. | `LeanSieve/LinearSieve/Iterates.lean`. BJS, Section 2.1. The induction was written for this plan. |
| L11 | planned | | L5, L7, L8, L9, L10 | The induction on `n`. Let the primes of `P` be below `z`. Let `V (u) ≤ K V (y) log y / log u` for `1 < u ≤ y ≤ z` with `1 ≤ K ≤ 1 + ε`. Then `T_n (D, z) ≤ V (z) (f_n (s) + ε τ_n e ^ 2 h (s))` for `s ≥ 1` and odd `n`, and for `s ≥ 2` and even `n`. The numbers `τ_n` do not depend on the sieve, and their sum is finite when `ε ≤ ε₀`. | BJS, Section 2.4, the lemma on `T_n (D, z)` and the two lemmas on `τ_n` |
| L12 | proved |  | L10 | The sums `A = 1 + ∑ f_n` over odd `n` on `[1, ∞)` and `B = 1 - ∑ f_n` over even `n` on `[2, ∞)` converge. They satisfy `(s A)' = B (s - 1)` for `s > 3` and `(s B)' = A (s - 1)` for `s > 2`. `s A (s)` is constant on `[1, 3]`. `A - 1` and `1 - B` are at most `C h`. `A - 1 ≤ 2 e ^ 2 / (1 - α ^ 2) h` for `s ≥ 1` and `1 - B ≤ 2 e ^ 2 α / (1 - α ^ 2) h` for `s ≥ 2`. `A` is continuous on `[1, ∞)` and `B` on `[2, ∞)`. | `LeanSieve/LinearSieve/Series.lean`. BJS, Section 2.1. The proof was written for this plan. Proof: `LeanSieve.LinearSieve.summable_sieveIter_odd`, `LeanSieve.LinearSieve.summable_sieveIter_even`, `LeanSieve.LinearSieve.hasDerivAt_mul_seriesUpper`, `LeanSieve.LinearSieve.hasDerivAt_mul_seriesLower`, `LeanSieve.LinearSieve.mul_seriesUpper_of_le_three`, `LeanSieve.LinearSieve.oddSum_le`, `LeanSieve.LinearSieve.evenSum_le`, `LeanSieve.LinearSieve.continuousOn_seriesUpper`, `LeanSieve.LinearSieve.continuousOn_seriesLower` |
| L13 | proved | `ExpIntegralLimit` |  | The integral of `(1 - exp (-u)) / u` over `[0, z]` minus `log z` tends to `γ` as `z → ∞`. | `LeanSieve/LinearSieve/ExpIntegral.lean`, from `Real.eulerMascheroniConstant_eq_neg_integral_log` of Mathlib. |
| L14 | planned | | L13 | The adjoint function `p (s)`, the integral of `exp (-s z - E z)` over `z ≥ 0`, where `E z` is the integral of L13. For `s > 0`: `s p' (s) = -p (s + 1)`. `s p (s) → 1` as `s → ∞`. `p (1) = exp (-γ)`. | Written for this plan. No text was read. |
| L15 | planned | | L1, L12, L14 | For a linear sieve pair, `F = A` on `[1, ∞)` and `f = B` on `[2, ∞)`. The proof shows `B (2) = 0` with the adjoint function `s - 1`, as in L6. It shows `3 A (3) = 2 exp γ` with `p`: `s p (s) (A + B)(s)` plus the integral of `p (x + 1) (A + B)(x)` over `[s - 1, s]` is constant for `s ≥ 2`, its limit is 2, and its value at 2 is `3 A (3) p (1)`. Then L1 gives the equality. So `f ≤ 1 ≤ F`, and `F - 1` and `1 - f` are at most `C h`. | Written for this plan. No text was read. |
| L16 | planned | | L4, L11, L15 | The main term of the beta sieve with `β = 2`, under the hypothesis of L11 with `ε ≤ ε₀`: `∑ λ⁺ d * g d ≤ V (F(s) + C ε h (s))` for `s ≥ 1` and `∑ λ⁻ d * g d ≥ V (f(s) - C ε h (s))` for `s ≥ 2`. | BJS, Section 2.4, the proposition on `G (z, λ±)` |
| L17 | planned | | L0, L2 | Two sieves in a row. For `d` a product of primes of `P` from `w` to `z`, the members of the sequence that `d` divides form a `BoundingSieve` with the primes of `P` below `w`, mass `X g d` and remainders `rem (d e)`. L0 for each `d` and L2 for the primes from `w` to `z` give `S ≤ X V (w) (∑ λ⁺ d * g d + E V (w) / V (z)) + R` and the lower bound. `E` is the error factor of L0 at level `D₁`. `R` is the remainder sum over `d e < D₁ D₂`. | Written for this plan. No text was read. |

BJS is M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's
theorem and the linear sieve*, arXiv:2207.09452, Section 2. That text proves the induction
of L11 and the bounds of L9. It takes the identity of L4, the inequality of L8, the bound of
L10 and the series of L12 from Chapter 9 of M. B. Nathanson, *Additive Number Theory: The
Classical Bases*. This project did not read that book. A proof of a node that depends on it
must check the statement first.

The nodes with the real difficulty:

- L15 and L14. The constant `2 exp γ` enters the proof here and nowhere else. Without L15
  the method proves the linear sieve for the functions `A` and `B` of L12 only.
- L11. Each step of the induction loses a factor `α + O(ε)`, and `α` is about 0.96.

The lower beta sieve weights are not `BoundingSieve.IsLowerMoebius`. The weights are zero
outside the divisors of `P`, so the divisor sum at a prime that does not divide `P` is 1.
`not_isLowerMoebius_betaSieveWeight_false` proves this. The lower sieve inequality of L2
uses the indicator of `Nat.Coprime n P`.

atlas-lean states another form of L3 as the target `calzado_linear_sieve`. That form has a
sum hypothesis and a stronger error term. A proof of L3 here does not give that target.

A second choice of parameters is proved beside the first: `y = N ^ (3 / 10)` in place of
`N ^ (1 / 3)`. `chen_weighted_inequality_three` has one more count, the `p + 2` that are a
product of three primes at least `y`. `chen_constant_three_tenths_ge` gives the constant
`1 / 25` in place of `1 / 80`. C6 must then bound two classes of products. The files are
`LeanSieve/Chen/WeightedExtended.lean`, `NumericalExtended.lean` and `ConstantExtended.lean`.
The plan has not yet chosen between the two.

### Stage 2: the three sums

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| C1 | proved | `ChenWeightedInequality` | | The weighted inequality, for `1 < z ≤ y` and `N + 2 < y ^ 3`: the count of `p ≤ N` with `IsP2 (p + 2)` is at least `S - (1 / 2) ∑ S_q - (1 / 2) T - E`. The sum is over the primes `z ≤ q < y`. `T` counts the `p` with `p + 2 = p₁ p₂ p₃` and `z ≤ p₁ < y ≤ p₂ ≤ p₃`. `E` counts the `p` with `q ^ 2 ∣ p + 2` for such a `q`, and `E ≤ 2 (N + 2) / z`. | `LeanSieve/Chen/Weighted.lean` |
| C2 | proved | `ShiftedPrimeSieveExists` | | The sieve for `A`: density `g(p) = 1 / (p - 1)` for odd `p`, `g(2) = 0`. The remainder at odd `d` is the error of the primes in the class `-2` modulo `d`. The sieve has dimension 1. `V(z)` differs from `2 e ^ (-γ) / log z` times the partial product of the twin prime constant by at most `C / (log z) ^ 2`. | Mertens' third theorem of PrimeNumberTheoremAnd |
| C3 | proved | `ShiftedPrimeRemainderSum` |  | The remainder sum, for each `A > 0` and `N ≥ 3`: the sum of the absolute remainders of the sieve for `A` over `d ≤ D`, with `D ≤ N ^ (1 / 2) / (log N) ^ B`, is at most `C N / (log N) ^ A`. The same bound holds for the sum over the primes `q` in `[z, y)` of the remainder sums of the sieves with `q` to level `D / q`. | `LeanSieve/Chen/RemainderSum.lean`. Bombieri–Vinogradov of formal-papers, copied in `vendor/`. Proof: `LeanSieve.Chen.exists_sum_abs_rem_shiftedPrimeSieve_le`, `LeanSieve.Chen.exists_sum_primesBetween_sum_abs_rem_le` |
| C4 | planned | | L3, C2, C3 | Lower bound for `S(A, z)` with `f(4)`. | |
| C5 | planned | | L3, C2, C3 | Upper bound for `∑ S(A_q, z)` with `F(4 - 8 u)`, where `q = N ^ u`. | |
| C6 | planned | | L3 | The switching step: an upper bound for `S(B, y)` with `F`. The remainder sum for `B` needs a Bombieri–Vinogradov estimate for the products `p₁ p₂ p₃`. | The large sieve of formal-papers |
| C7 | proved | `ChenConstantBound` | L1 | The numerical inequality: the main terms of C4, C5 and C6 leave a positive constant. With `I` the integral of `log (2 - 3 β) / (β (1 - β))` over `[1 / 8, 1 / 3]`: `I < 37 / 100`, `81 / 200 < log (3 / 2)`, and `f(4)` minus half the integral of `F(4 - 8 u) / u` minus `e ^ γ I / 4` is at least `1 / 80`. | Bordignon, Johnston and Starichkova, arXiv:2207.09452, Lemma 52 |
| C8 | stated | `ChenTwinCountBound` | C1, C4, C5, C6, C7 | The lower bound `c N / (log N) ^ 2` for the count of `p ≤ N` with `IsP2 (p + 2)`. | |
| C9 | stated | `ChenTwinTheorem` | C8 | Infinitely many primes `p` have `IsP2 (p + 2)`. | |

### Stage 3: the Goldbach form

`ChenGoldbachTheorem` repeats stage 2 for `A = {N - p : p < N, p ∤ N}`. The density and the
constant then depend on `N`, so each estimate of stage 2 must be uniform in `N`.

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| G1 | stated | `ChenGoldbachTheorem` | L3 | Each large even number is the sum of a prime and a number with `IsP2`. The nodes between L3 and this node are not written. | |

### Open questions

- C6 is the node with the highest risk. The estimate for the products `p₁ p₂ p₃` is not
  the Bombieri–Vinogradov theorem as formal-papers states it.

References: J. R. Chen, Sci. Sinica 16 (1973), 157–176. M. B. Nathanson, *Additive Number
Theory: The Classical Bases*, Chapters 9 and 10.

## Later targets

No target is chosen. The earlier candidates, the fundamental lemma and Brun–Titchmarsh with
main term `(2 + ε) y / log y`, are proved in other projects. See
[prior-art.md](prior-art.md) for the survey and for the results that the survey did not
find.
