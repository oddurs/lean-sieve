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
| L1 | proved | | | The functions `F` and `f`: continuous solutions of `(s F(s))' = f(s - 1)` and `(s f(s))' = F(s - 1)` with `F(s) = 2 e ^ γ / s` for `s ≤ 3` and `f(s) = 0` for `s ≤ 2`. The pair exists and is unique. `f(s) = 2 e ^ γ log (s - 1) / s` on `[2, 4]`, so `f(4) = e ^ γ log 3 / 2`. The bounds `F ≥ 1 ≥ f` are not proved. | `LeanSieve/LinearSieve/Functions.lean` |
| L2 | planned | | | The beta sieve with `β = 2`: the weights are upper and lower Möbius weights with support below `D`. | The beta sieve weights of formal-papers |
| L3 | stated | `LinearSieve` | L0, L1, L2 | The linear sieve of Jurkat and Richert, in the form of Rosser and Iwaniec: for a sieve of dimension 1, `S ≤ X V (F(s) + C (log D) ^ (-1 / 6)) + R` for `s ≥ 1` and `S ≥ X V (f(s) - C (log D) ^ (-1 / 6)) - R` for `s ≥ 2`, with `s = log D / log z` and `R` the remainder sum to level `D`. | *Opera de Cribro*, Theorem 11.12, as Heath-Brown and Li quote it in arXiv:1504.00533 |

atlas-lean states another form of L3 as the target `calzado_linear_sieve`. That form has a
sum hypothesis and a stronger error term. A proof of L3 here does not give that target.

### Stage 2: the three sums

| Node | State | Statement | Needs | Description | Source |
|---|---|---|---|---|---|
| C1 | proved | | | The weighted inequality, for `1 < z ≤ y` and `N + 2 < y ^ 3`: the count of `p ≤ N` with `IsP2 (p + 2)` is at least `S - (1 / 2) ∑ S_q - (1 / 2) T - E`. The sum is over the primes `z ≤ q < y`. `T` counts the `p` with `p + 2 = p₁ p₂ p₃` and `z ≤ p₁ < y ≤ p₂ ≤ p₃`. `E` counts the `p` with `q ^ 2 ∣ p + 2` for such a `q`, and `E ≤ 2 (N + 2) / z`. | `LeanSieve/Chen/Weighted.lean` |
| C2 | planned | | | The sieve for `A`: density `g(p) = 1 / (p - 1)` for odd `p`, `g(2) = 0`, dimension 1, and `V(z)` in terms of the twin prime constant and `log z`. | Mertens' theorem |
| C3 | planned | | | The remainder sum for `A` to level `N ^ (1 / 2) / (log N) ^ B` is `O(N / (log N) ^ 3)`. | Bombieri–Vinogradov of formal-papers |
| C4 | planned | | L3, C2, C3 | Lower bound for `S(A, z)` with `f(4)`. | |
| C5 | planned | | L3, C2, C3 | Upper bound for `∑ S(A_q, z)` with `F(4 - 8 u)`, where `q = N ^ u`. | |
| C6 | planned | | L3 | The switching step: an upper bound for `S(B, y)` with `F`. The remainder sum for `B` needs a Bombieri–Vinogradov estimate for the products `p₁ p₂ p₃`. | The large sieve of formal-papers |
| C7 | planned | | | The numerical inequality: the main terms of C4, C5 and C6 leave a positive constant. | Interval arithmetic |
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
