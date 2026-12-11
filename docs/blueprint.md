# Blueprint

The dependency graph of the statements. Each row of a node table is one node. The tables
are the only record of the state of a node. `scripts/check-blueprint` reads them and
compares them with `Audit.lean`. `scripts/task lint` runs the check.

## Format of a node table

Each node table has these six columns, in this order. A cell cannot contain the character
`|`. Each line that starts with `|` in this file must be a line of a node table.

- **Node**: the id, one capital letter and a number. Each id occurs once.
- **State**: `proved` when the proof is merged. `stated` when the statement is in
  `Challenge/` and the proof is absent. `planned` when no statement is in `Challenge/`.
- **Statement**: the name of the statement in `Challenge/`, without the namespace. The
  cell is empty for a node that has no statement of its own.
- **Needs**: the ids of the nodes that the proof uses, with commas between them.
- **Description**: what the node says.
- **Source**: the file of the proof, or what the node needs from outside the plan.

The check enforces these rules:

- A `proved` node with a statement has an `audit` line in `Audit.lean`. Each `audit` line
  has a `proved` node.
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
| T1 | proved | | | The number of roots of `a (a + 2)` modulo `d` is multiplicative in `d`. It is 1 for `d = 2` and 2 for an odd prime. | `RootCount.lean` |
| T2 | proved | | T1 | The count of `n < N` with `d ∣ n (n + 2)` differs from `ρ(d) N / d` by at most `ρ(d)`. | `RootCount.lean`, `Sieve.lean` |
| T3 | proved | | T2 | The sieve `twinSieve`, and its sifted sum bounds the twin primes above `z`. | `Sieve.lean`, `Count.lean` |
| T4 | proved | | T1, T3 | The Selberg sum is at least `(log z) ^ 2 / 64`. | `BoundingSum.lean` |
| T5 | proved | | T2, T3 | The remainder sum is at most `z (1 + log z) ^ 6`. | `Sieve.lean` |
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
| L2 | proved | | | The beta sieve with a parameter `β ≥ 1`, so with `β = 2`. For `1 < D`: `S ≤ X ∑ λ⁺ d * g d + R` and, when all primes of `P` are below `D`, `S ≥ X ∑ λ⁻ d * g d - R`. The weights are `μ d` or 0, and `R` is the sum of the remainders with `d < D`. | `LeanSieve/LinearSieve/BetaSieve.lean`, from the beta sieve weights of formal-papers |
| L3 | stated | `LinearSieve` | L0, L1, L2, L6, L16, L17 | The linear sieve of Jurkat and Richert, in the form of Rosser and Iwaniec: for a sieve of dimension 1, `S ≤ X V (F(s) + C (log D) ^ (-1 / 6)) + R` for `s ≥ 1` and `S ≥ X V (f(s) - C (log D) ^ (-1 / 6)) - R` for `s ≥ 2`, with `s = log D / log z` and `R` the remainder sum to level `D`. The proof takes `D = D₁ D₂` with `D₁ = D ^ δ`, `δ = (log D) ^ (-1 / 6)`, and `w` with `log w = (log D) ^ (5 / 6) / log log D`. L17 sifts the primes below `w` to level `D₁`. L16 sifts the primes from `w` to `z` to level `D₂` with `ε = L / log w`. The change from `log D₂ / log z` to `s` costs `O(δ)`, by L6 and the equations of the pair. For `z < w` and for a bounded `D` the statement follows from L0, `f ≤ 1 ≤ F` and `0 ≤ S`. For `D₂ < z` the upper bound uses the sieve with the primes below `D₂`, and for `D₂ < z ^ 2` the lower bound is at most zero. | *Opera de Cribro*, Theorem 11.12, as Heath-Brown and Li quote it in arXiv:1504.00533. The reduction to L16 and L17 was written for this plan. |
| L4 | proved | | | The main term identity for each `β`: `∑ λ± d * g d - V = ± ∑ m, T (m)`. The boundary sum `T (m)` is over the primes `p` of `P` and the divisors `a` of the product of the larger primes of `P`, with `m` prime factors, such that `a` is a beta sieve divisor of the active parity and `a p ^ (β + 1) ≥ D`. The term is `g p * V (p) * g a`. `T (m)` is nonnegative. It is zero when `m` has the wrong parity. In the source, `T (n - 1)` is `T_n (D, z)`. | `LeanSieve/LinearSieve/BetaSieve.lean`. BJS, Section 2.4, proof of the proposition on `G (z, λ±)` |
| L5 | proved | | L4 | The first boundary sum of the upper sieve: `T_1 (D, z) = V (D ^ (1 / (β + 1))) - V (z)`. The first product is over the primes `q` of `P` with `q ^ (β + 1) < D`. | `LeanSieve/LinearSieve/BetaSieve.lean`. BJS, Section 2.4, case `n = 1` of the lemma on `T_n (D, z)` |
| L6 | proved | `LinearSieveMonotone` | L1 | For a linear sieve pair: `s (s - 1) (F - f)(s)` is the integral of `x (F - f)(x)` over `[s - 1, s]` for `s ≥ 2`. So `f < F` on `(0, ∞)`, `F` is antitone, `f` is monotone, and `0 ≤ f`. | `LeanSieve/LinearSieve/Monotone.lean`. The inner product method with the adjoint function `s - 1`. No text was read for this proof. |
| L7 | proved |  | L4 | The recursion on the largest prime, for each `β` and each `m`: `boundarySum upper P g D β (m + 1)` is the sum of `g r * boundarySum (!upper) P_r g (D / r) β m` over the primes `r` of `P`. `P_r` is the product of the primes of `P` below `r`. For the upper sieve the sum has the primes with `r ^ (β + 1) < D` only. With `β = 2` this is `T_n (D, z) = ∑ g p * T_(n-1) (D / p, p)` for `n ≥ 2`. | `LeanSieve/LinearSieve/Recursion.lean`. BJS, Section 2.4, definition of `T_n (D, z)`. The recursion is not written there. The proof was written for this plan. |
| L8 | proved |  |  | Partial summation with a hypothesis on one side. Let `S` be a finite set of numbers in `[a, z)` with `1 < a`. Let `V (u)` be the product of `1 - g q` over the `q` of `S` below `u`. Let `g q ≤ 1` and `V (u) ≤ K V (z) log z / log u` for `a ≤ u ≤ z`. Let `φ` be nonnegative and increasing on `[a, z]`. Then the sum of `g p * V (p) * φ p` over `S` is at most `V (z) ((K - 1) φ z + K ∫ φ u * log z / (u (log u) ^ 2))`, with the integral over `a ≤ u ≤ z`. For `φ u = Φ (log D / log u - 1)` with `Φ` continuous, antitone and nonnegative, the bound is `V (z) ((K - 1) Φ (s - 1) + (K / s) ∫ Φ (t - 1))`, with the integral over `s ≤ t ≤ log D / log a`. | `LeanSieve/LinearSieve/PartialSummation.lean`. BJS, Section 2.4, the display after the reference to Lemma 9.8 of Nathanson. The proof by induction on the largest member of `S` was written for this plan. |
| L9 | proved |  |  | The weight `h`: `h s = exp (-2)` for `s ≤ 2`, `exp (-s)` on `[2, 3]`, `3 exp (-s) / s` for `s ≥ 3`. With `H s` the integral of `h (t - 1)` over `t > s` and `α = exp 2 * H 2 / 2`: `H s ≤ α s h s` for `s ≥ 2`, `H 3 ≤ α s h s` for `1 ≤ s ≤ 3`, and `0.96 < α < 0.961`. Also `h (s - 1) ≤ (4 e / 3) h s` for `s ≥ 2`. | `LeanSieve/LinearSieve/Weight.lean`. BJS, Section 2.3, both lemmas, with the one constant `α`. |
| L10 | proved |  | L9 | The functions `f_n` as `sieveIter n`, for `n ≥ 1`: `s f_1 (s) = 3 - s` on `(0, 3]` and `f_1 = 0` above 3. For `n ≥ 2`, `s f_n (s)` is the integral of `f_(n-1) (t - 1)` over `t > max (s, c)` with `c = 2` for even `n` and `c = 3` for odd `n`. Each `f_n` is continuous, nonnegative and antitone on `(0, ∞)`. `f_n ≤ 2 e ^ 2 α ^ (n - 1) h` for odd `n` and `s ≥ 1`, and for even `n` and `s ≥ 2`. | `LeanSieve/LinearSieve/Iterates.lean`. BJS, Section 2.1. The induction was written for this plan. |
| L11 | planned | | L5, L7, L8, L9, L10 | The induction on `n`. Let the primes of `P` be below `z`. Let `V (u) ≤ K V (y) log y / log u` for `1 < u ≤ y ≤ z` with `1 ≤ K ≤ 1 + ε`. Then `T_n (D, z) ≤ V (z) (f_n (s) + ε τ_n e ^ 2 h (s))` for `s ≥ 1` and odd `n`, and for `s ≥ 2` and even `n`. The numbers `τ_n` do not depend on the sieve, and their sum is finite when `ε ≤ ε₀`. | BJS, Section 2.4, the lemma on `T_n (D, z)` and the two lemmas on `τ_n` |
| L12 | proved |  | L10 | The sums `A = 1 + ∑ f_n` over odd `n` on `[1, ∞)` and `B = 1 - ∑ f_n` over even `n` on `[2, ∞)` converge. They satisfy `(s A)' = B (s - 1)` for `s > 3` and `(s B)' = A (s - 1)` for `s > 2`. `s A (s)` is constant on `[1, 3]`. `A - 1` and `1 - B` are at most `C h`. `A - 1 ≤ 2 e ^ 2 / (1 - α ^ 2) h` for `s ≥ 1` and `1 - B ≤ 2 e ^ 2 α / (1 - α ^ 2) h` for `s ≥ 2`. `A` is continuous on `[1, ∞)` and `B` on `[2, ∞)`. | `LeanSieve/LinearSieve/Series.lean`. BJS, Section 2.1. The proof was written for this plan. |
| L13 | proved |  |  | The integral of `(1 - exp (-u)) / u` over `[0, z]` minus `log z` tends to `γ` as `z → ∞`. | `LeanSieve/LinearSieve/ExpIntegral.lean`, from `Real.eulerMascheroniConstant_eq_neg_integral_log` of Mathlib. |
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
| C3 | proved |  |  | The remainder sum, for each `A > 0` and `N ≥ 3`: the sum of the absolute remainders of the sieve for `A` over `d ≤ D`, with `D ≤ N ^ (1 / 2) / (log N) ^ B`, is at most `C N / (log N) ^ A`. The same bound holds for the sum over the primes `q` in `[z, y)` of the remainder sums of the sieves with `q` to level `D / q`. | `LeanSieve/Chen/RemainderSum.lean`. Bombieri–Vinogradov of formal-papers, copied in `vendor/`. |
| C4 | planned | | L3, C2, C3 | Lower bound for `S(A, z)` with `f(4)`. | |
| C5 | planned | | L3, C2, C3 | Upper bound for `∑ S(A_q, z)` with `F(4 - 8 u)`, where `q = N ^ u`. | |
| C6 | planned | | L3, C10, C11, C16, C17 | The switching step. For each `ε > 0` and each large `N`, with `z = N ^ (1 / 8)` and `y = N ^ (1 / 3)`: `T ≤ (e ^ γ / 2) (c + ε) π(N) V(z)`, where `c` is the integral of C7. For `y = N ^ (3 / 10)` the same bound holds for `T` and for the count `T₃` of `tripleCount3`, with the two integrals of `ConstantExtended.lean`. The proof is C11 with `X` the number of the pairs, `D = N ^ (1 / 2) / (log N) ^ B` and `u = D ^ (1 / 3)`. C16 bounds the remainder sum and C17 bounds `X`. The node is an assembly of one sitting. | BJS, Section 8, the theorem on `S(B, P(y))`. Wu, arXiv:0705.1652, Section 10, step 4, display (10.6). |
| C7 | proved | `ChenConstantBound` | L1 | The numerical inequality: the main terms of C4, C5 and C6 leave a positive constant. With `I` the integral of `log (2 - 3 β) / (β (1 - β))` over `[1 / 8, 1 / 3]`: `I < 37 / 100`, `81 / 200 < log (3 / 2)`, and `f(4)` minus half the integral of `F(4 - 8 u) / u` minus `e ^ γ I / 4` is at least `1 / 80`. | Bordignon, Johnston and Starichkova, arXiv:2207.09452, Lemma 52 |
| C8 | stated | `ChenTwinCountBound` | C1, C4, C5, C6, C7 | The lower bound `c N / (log N) ^ 2` for the count of `p ≤ N` with `IsP2 (p + 2)`. | |
| C9 | stated | `ChenTwinTheorem` | C8 | Infinitely many primes `p` have `IsP2 (p + 2)`. | |
| C10 | proved | | C2 | The sieve of the switching step, `switchedSieve N M u X`, for a finite set `M` of positive numbers. The sequence is the family of the numbers `m k - 2` for `m` in `M` and `k` prime with `m k ≤ N + 2`, with multiplicity. The sieving primes are the odd primes below `u` and the density is the density of C2. For odd `d` the remainder is the number of the pairs with `m k ≡ 2` modulo `d`, minus `X / φ(d)`. The sieve has dimension 1. For `M` the set of the `p₁ p₂` with `z ≤ p₁ < y ≤ p₂` and `p₁ p₂ ^ 2 ≤ N + 2`, `T` is at most the sifted sum plus `u`. For `M` the set of the `p₁ p₂` with `y ≤ p₁ ≤ p₂` and `p₁ p₂ ^ 2 ≤ N + 2`, the same holds for `T₃`. With `d = 1` the number of the pairs is the sum of `π((N + 2) / m)` over `M`. | `LeanSieve/Chen/Switching.lean`. Wu, arXiv:0705.1652, Section 10, step 4: the sequence with a free prime `p ≤ N / m`. |
| C11 | proved | | C2, C10 | The switching step with two hypotheses. Let the statement `LinearSieve` hold, and let `E` bound the remainder sum of C10 to level `D`. Then for `2 < z ≤ u ≤ D ≤ u ^ 3`: `T ≤ X (2 e ^ γ (V(z) log z + C / log z) / log D + C (log D) ^ (-1 / 6)) + E + u`. The same bound holds for `T₃`. The proof uses `F(s) = 2 e ^ γ / s` for `s ≤ 3` and `V(u) log u ≤ V(z) log z + C / log z`. With `log D = (1 / 2 - ε) log N` and `z = N ^ (1 / 8)` the main term is `(e ^ γ / 2) X V(z) / (1 - 2 ε)`. | `LeanSieve/Chen/Switching.lean`, `tripleCount_le_of_linearSieve` and `tripleCount3_le_of_linearSieve`. The theorems take `Challenge.LinearSieve` as a hypothesis, so the node does not need L3. |
| C12 | planned | | | The bilinear large sieve with the condition `m k ≤ N`, for all moduli. Let `α` have support in `(M₁, M₂]` and `β` in `[1, M₂]`, with mean squares at most `B_α` and `B_β`. Then the sum over `P < d ≤ Q` of `1 / φ(d)` times the sum over the primitive characters `χ` modulo `d` of the norm of the sum of `α m * β k * χ(m k)` over `m k ≤ N` is at most `64 (log M₂ + 2) (log N + 2) ^ 2 (log Q + 1) (B_α B_β) ^ (1 / 2) (N / P + 2 (N M₂) ^ (1 / 2) + Q N ^ (1 / 2))`, with logarithms to base 2. The work is a copy of two files into `vendor/`. | formal-papers, `LargeSieve.compositeModulus_globalBilinear_le` in `PaperLib/NumberTheory/Sieve/CompositeConductorBV.lean`, at the commit of `vendor/`. That file is not in `vendor/`. It imports `ReciprocalTotient.lean`, files of `vendor/` and Mathlib only. Both files were read and not built. |
| C13 | planned | | | Prime character sums for a small modulus. For each `A > 0` a `C` exists such that, for `x ≥ 3`, `r ≤ (log x) ^ A`, a character `χ ≠ 1` modulo `r` and `t ≤ x`, the norm of the sum of `χ(p)` over the primes `p ≤ t` is at most `C x / (log x) ^ A`. The proof passes from `ψ` to `θ` and then sums by parts, as C3 does for real weights. | formal-papers, `exists_psiTwist_exp_bound` in `vendor/`. A model of the proof is the private lemma `norm_sum_Ioc_prime_dirichletCharacter_le_sw` of `SemiprimeSieve/MinorantEquidistribution.lean` in formal-papers. |
| C14 | planned | | | The reduction to primitive characters. Let `q` be squarefree, let `c` be coprime to `q`, and let `α` be a bounded function. The count of the pairs `(m, k)` with weight `α m`, `k` prime, `m k ≤ N` and `m k ≡ c` modulo `q`, minus `1 / φ(q)` times the count with `m k` coprime to `q`, has absolute value at most `1 / φ(q)` times the sum over the `r > 1` that divide `q` and over the primitive characters `χ` modulo `r` of the norm of the sum of `α m * χ(m k)` over the pairs with `m k ≤ N` and `m k` coprime to `q / r`. | BJS, Section 4.2, the first display of the proof of the lemma on the bilinear form. Models in Lean: `Chebyshev.maxPsiModError_le_sum_divisors_primitive` and `maxPiBetaDiscrepancy_le_sum_divisors_primitive` of formal-papers. |
| C15 | planned | | C12, C13, C14 | The mean value theorem for the products of a number and a prime. For each `A > 0` and each `δ` in `(0, 1 / 2)`, numbers `B` and `C` exist such that, for `N ≥ 3`, each `α` with values in `[-1, 1]` and support in `(N ^ δ, N ^ (1 - δ)]`, and `Q ≤ N ^ (1 / 2) / (log N) ^ B`: the sum over the odd squarefree `q ≤ Q` of the absolute value of the discrepancy of C14 with `c = 2` is at most `C N / (log N) ^ A`. For `r ≤ (log N) ^ B'` the proof uses C13 for the sum over `k ≤ N / m`. For larger `r` it uses C12 for each cofactor `s = q / r`, with the coefficients restricted to the numbers coprime to `s`, and the sum of `1 / φ(s)`. | Wu, arXiv:0705.1652, Lemma 2.3, first bound, with `f = α`: the theorem of Pan and Ding. Wu does not prove it. The plan of the proof is the proof of the lemma on the bilinear form in BJS, Section 4.2. C12 has the condition `m k ≤ N`, so the split of `p₁` into short intervals of BJS, Section 8, is not necessary. No Lean project has this statement. |
| C16 | planned | | C10, C15 | The remainder sum of C10. Let each prime factor of each member of `M` be at least `z ≥ N ^ δ`, and let `M` be a subset of `(N ^ δ, N ^ (1 - δ)]`. With `X` the number of the pairs, the sum over the odd squarefree `d ≤ N ^ (1 / 2) / (log N) ^ B` of the absolute value of the remainder at `d` is at most `C N / (log N) ^ A`. The pairs with `m` not coprime to `d` add at most `C N (log N) ^ 2 / z`. A pair with `k` a divisor of `d` is in no class `2` modulo `d`, and the count of such pairs adds at most `C N ^ (1 - δ) (log N) ^ 2`. | Wu, arXiv:0705.1652, Section 10, the bounds (10.7) and (10.8) for `R₃` and `R₄`. |
| C17 | planned | | C10 | The number of the pairs. For each `ε > 0` and each large `N`, with `z = N ^ (1 / 8)` and `y = N ^ (1 / 3)`: the sum of `π((N + 2) / (p₁ p₂))` over the pairs of C10 is at most `(c + ε) N / log N`, with `c` the integral of C7. For `y = N ^ (3 / 10)` the two sums are at most `(c₁ + ε) N / log N` and `(c₃ + ε) N / log N`, with the integrals of `ConstantExtended.lean`. The proof needs `π(t) ≤ (1 + ε) t / log t` and a lemma that this plan does not have: for a positive monotone `g` on `[a, b]`, the sum of `g(p) / p` over the primes `a ≤ p < b` is at most the integral of `g(t) / (t log t)` plus `E max (g(a), g(b))`, where `E` bounds the error of Mertens' second theorem on `[a, b]`. | BJS, Section 8, the lemma on the size of the set (Lemma 52), and Section 3, the lemma on sums over primes, from Greaves. Mertens' second theorem with the error `C / log x` is in PrimeNumberTheoremAnd, `IEANTN/Mertens.lean`. |

### Stage 3: the Goldbach form

`ChenGoldbachTheorem` repeats stage 2 for `A = {N - p : p < N, p ∤ N}`. The density and the
constant then depend on `N`, so each estimate of stage 2 must be uniform in `N`.

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| G1 | stated | `ChenGoldbachTheorem` | L3 | Each large even number is the sum of a prime and a number with `IsP2`. The nodes between L3 and this node are not written. | |

### Open questions

- C15 is the node with the highest risk. It is the only node of the switching step that no
  Lean project has. See the next section.

### The switching step

`T` counts the primes `p ≤ N` with `p + 2 = p₁ p₂ p₃` and `z ≤ p₁ < y ≤ p₂ ≤ p₃`. The
step counts the same numbers as members of a set of products that are 2 more than a prime.
An upper bound sieve of dimension 1 with level near `N ^ (1 / 2)` bounds that count.

The sequence of C10 has the pairs `(m, k)` with `m = p₁ p₂` and `k` a prime, and the one
condition `m k ≤ N + 2`. It has the pairs with `k < p₂` also. Their number is at most
`C N / (log N) ^ 2`, and the sum of C17 counts them. This is the sequence of Wu. BJS and
Nathanson keep `p₂ ≤ p₃` and cut the range of `p₁` into intervals `[w, (1 + ε₀) w)`, so
that each part is a product of two independent ranges. The bilinear large sieve of C12
has the condition `m k ≤ N`, so the plan does not need the cut.

The Bombieri–Vinogradov theorem of C3 does not give C15. For a fixed `m` the free prime
`k` is at most `N / m`, and the moduli go up to `N ^ (1 / 2)`, which is more than
`(N / m) ^ (1 / 2)`. The proof of C15 must use the sum over `m`. It expands the condition
`m k ≡ 2` in characters, and the Cauchy–Schwarz inequality and the large sieve bound the
sum over the two factors together.

What the sources say about C15:

- BJS, Section 4.2, last lemma (the bilinear form): a rectangle `n < X`, `Z ≤ p < Y`, level
  `(X Y) ^ (1 / 2) / (log Y) ^ 10`, with explicit constants. The proof writes each
  character as a primitive character modulo `r` times a principal character modulo `s`. For
  `r < (log x₂) ^ 10`, with `x₂ = Y / (log Y) ^ 15`, it uses a Siegel–Walfisz bound for the
  sum of `χ(p)`. For larger `r` it uses the Cauchy–Schwarz inequality and the large sieve
  on dyadic ranges of `r`. The text says that the proof follows Theorem 10.7 of Nathanson.
- Wu, Lemma 2.3: the theorem of Pan and Ding, quoted from the book of Pan and Pan,
  Corollary 8.12. It has the condition `m p ≤ y` and the maximum over `y ≤ x` and over the
  classes. Wu gives no proof. This project did not read the book.
- R. Baxter, *Chen's Theorem*, notes at Columbia University, 2024, Theorem 10.6: the notes
  cut the range of `p₁` and name the Bombieri–Vinogradov theorem for the remainder. They
  do not state the bilinear theorem.

What Lean projects have. The commits are the commit of `vendor/` for formal-papers,
`c213f6f` for goldbach-lean and `43f0988` for formal-math.

- formal-papers has each ingredient: the large sieve for characters, the bilinear form
  with the condition `m k ≤ N` (C12), and the Siegel–Walfisz bound for `ψ` with a
  character. It proves a theorem of the same kind for the products `p₁ p₂` of two primes
  in `(N, 2 N]`, `motohashi_bombieri_vinogradov_semiprime_half`, with level
  `N ^ (1 / 2 - ε)`. That proof is the model for C13, C14 and C15. Its lemmas are stated
  for two fixed prime indicators, so C15 does not follow from them.
- goldbach-lean has a threshold for Chen's theorem under the generalized Riemann
  hypothesis, `chenThreshold13375_of_deep_closed`. The bound for `S(B, P(y))` is a
  hypothesis of that theorem, `Thm7J`.
- formal-math, `proofs/green64`, has a bilinear estimate for its own smooth weights with
  the shift `m n = u + 2`. Only the first section of `docs/bilinear.md` was read.

The nodes with the real difficulty are C15, then C14 and C17. C12 and C13 are copies and
adaptations of proofs that exist. A level `N ^ (1 / 2 - ε)` in C15 is enough for C6: it
changes the main term by the factor `1 / (1 - 2 ε)`.

References: J. R. Chen, Sci. Sinica 16 (1973), 157–176. M. B. Nathanson, *Additive Number
Theory: The Classical Bases*, Chapters 9 and 10. J. Wu, *Chen's double sieve, Goldbach's
conjecture and the twin prime problem*, arXiv:0705.1652. BJS is the text of stage 1.

## Later targets

No target is chosen. The earlier candidates, the fundamental lemma and Brun–Titchmarsh with
main term `(2 + ε) y / log y`, are proved in other projects. See
[prior-art.md](prior-art.md) for the survey and for the results that the survey did not
find.
