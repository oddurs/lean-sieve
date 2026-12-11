/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.Chen
public import Challenge.LinearSieve
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The steps of Chen's argument: statements

Three statements for the proof of `Challenge.ChenTwinCountBound`: the weighted inequality,
the sieve for the numbers `p + 2`, and the inequality between the constants of the main
terms. The statements use definitions from Mathlib, `Challenge.IsP2` and
`Challenge.IsLinearSievePair` only.

Notation in the comments: `N` is a natural number, `p` is a prime with `p ≤ N`, and `z ≤ y`
are real numbers. `γ` is `Real.eulerMascheroniConstant`.

## Sources

The plan of this project cites J. R. Chen, Sci. Sinica 16 (1973), 157–176, and
M. B. Nathanson, *Additive Number Theory: The Classical Bases*, Chapter 10. This project did
not read these texts. The statements were not compared with them.

The integral of `log (2 - 3 β) / (β (1 - β))` over `[1 / 8, 1 / 3]` is the integral of
Lemma 52 of M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's
theorem and the linear sieve*, arXiv:2207.09452.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The primes `p ≤ N` such that `q ∣ p + 2` and each prime factor of `p + 2` is at least `z`.
With `q = 1` the condition `q ∣ p + 2` is empty. -/
def shiftedSifted (N : ℕ) (z : ℝ) (q : ℕ) : Set ℕ :=
  {p | p ≤ N ∧ p.Prime ∧ q ∣ p + 2 ∧ ∀ r ∈ (p + 2).primeFactors, z ≤ (r : ℝ)}

/-- The primes `p ≤ N` such that `p + 2 = p₁ * p₂ * p₃` for primes with
`z ≤ p₁ < y ≤ p₂ ≤ p₃`. -/
def shiftedTriples (N : ℕ) (z y : ℝ) : Set ℕ :=
  {p | p ≤ N ∧ p.Prime ∧ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    z ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < y ∧ y ≤ (p₂ : ℝ) ∧ p₂ ≤ p₃ ∧ p + 2 = p₁ * p₂ * p₃}

/-- The primes `p ≤ N` such that `q ^ 2 ∣ p + 2` for a prime `q` with `z ≤ q < y`. -/
def shiftedSquares (N : ℕ) (z y : ℝ) : Set ℕ :=
  {p | p ≤ N ∧ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ q ^ 2 ∣ p + 2}

/-- Chen's weighted sieve inequality.

Let `1 < z ≤ y` and `N + 2 < y ^ 3`. Let `S_q` be the number of primes `p ≤ N` such that
`q ∣ p + 2` and each prime factor of `p + 2` is at least `z`. Let `T` be the number of primes
`p ≤ N` with `p + 2 = p₁ p₂ p₃` and `z ≤ p₁ < y ≤ p₂ ≤ p₃`. Let `E` be the number of primes
`p ≤ N` such that `q ^ 2 ∣ p + 2` for a prime `z ≤ q < y`. Then
`S_1 - (1 / 2) ∑ S_q - (1 / 2) T - E` is at most the number of primes `p ≤ N` with
`IsP2 (p + 2)`. The sum is over the primes `q` with `z ≤ q < y`. Also `E ≤ 2 (N + 2) / z`. -/
def ChenWeightedInequality : Prop :=
  ∀ (N : ℕ) (z y : ℝ), 1 < z → z ≤ y → (N + 2 : ℝ) < y ^ 3 →
    ((shiftedSifted N z 1).ncard : ℝ) -
          1 / 2 * ∑ᶠ q ∈ {q : ℕ | q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y},
            ((shiftedSifted N z q).ncard : ℝ) -
          1 / 2 * ((shiftedTriples N z y).ncard : ℝ) - ((shiftedSquares N z y).ncard : ℝ) ≤
        ({p : ℕ | p ≤ N ∧ p.Prime ∧ IsP2 (p + 2)}.ncard : ℝ) ∧
      ((shiftedSquares N z y).ncard : ℝ) ≤ 2 * (N + 2) / z

/-- A sieve for the numbers `p + 2` with dimension 1, and the size of its main term.

The constants `L` and `C` are absolute. For each `N`, each `z > 2`, each `q` and each real
`X`, a `BoundingSieve` `S` exists with these properties.

* The total mass is `X`. The sieving primes are the odd primes below `z`. The density at a
  sieving prime `p` is `1 / (p - 1)`.
* The sifted sum is the number of primes `p ≤ N` such that `q ∣ p + 2` and each prime factor
  of `p + 2` is at least `z`.
* For odd `d` coprime to `q`, the remainder at `d` is the number of primes `p ≤ N` with
  `q d ∣ p + 2`, minus `X / φ d`. When `2 ≤ N` and `q d ∣ 4`, the remainder is smaller by 1:
  the sieve does not count the prime 2.
* The sieve has dimension 1 with the constant `L`, in the form of the hypothesis of
  `Challenge.LinearSieve`.
* Let `V` be the product of `1 - 1 / (p - 1)` and let `W` be the product of
  `1 - 1 / (p - 1) ^ 2`, both over the sieving primes. `W` is the partial product of the twin
  prime constant. Then `1 / 2 < W`, and `V` differs from `2 e ^ (-γ) W / log z` by at most
  `C / (log z) ^ 2`. -/
def ShiftedPrimeSieveExists : Prop :=
  ∃ L C : ℝ, ∀ (N : ℕ) (z : ℝ) (q : ℕ) (X : ℝ), 2 < z → ∃ S : BoundingSieve,
    S.totalMass = X ∧
    (∀ p : ℕ, p ∈ S.prodPrimes.primeFactors ↔ p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) ∧
    (∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) ∧
    S.siftedSum = ((shiftedSifted N z q).ncard : ℝ) ∧
    (∀ d : ℕ, Odd d → Nat.Coprime q d →
      S.rem d = ({p : ℕ | p ≤ N ∧ p.Prime ∧ q * d ∣ p + 2}.ncard : ℝ) -
        (if 2 ≤ N ∧ q * d ∣ 4 then 1 else 0) - X / (Nat.totient d : ℝ)) ∧
    (∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
          (1 - S.nu p)⁻¹ ≤
        Real.log y / Real.log w * (1 + L / Real.log w)) ∧
    1 / 2 < ∏ p ∈ S.prodPrimes.primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2) ∧
    |∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p) -
        2 * Real.exp (-Real.eulerMascheroniConstant) *
          (∏ p ∈ S.prodPrimes.primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) / Real.log z| ≤
      C / Real.log z ^ 2

/-- The main terms of Chen's argument leave a positive constant.

For a linear sieve pair `(F, f)`: `f 4`, minus half the integral of `F (4 - 8 u) / u` over
`[1 / 8, 1 / 3]`, minus `e ^ γ / 4` times the integral of `log (2 - 3 β) / (β (1 - β))` over
`[1 / 8, 1 / 3]`, is at least `1 / 80`. -/
def ChenConstantBound : Prop :=
  ∀ F f : ℝ → ℝ, IsLinearSievePair F f →
    1 / 80 ≤ f 4 - 1 / 2 * (∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u) -
      Real.exp Real.eulerMascheroniConstant / 4 *
        ∫ β in (1 / 8 : ℝ)..1 / 3, Real.log (2 - 3 * β) / (β * (1 - β))

end Challenge
