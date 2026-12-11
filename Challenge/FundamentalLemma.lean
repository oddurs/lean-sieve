/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.SelbergSieve

/-!
# The fundamental lemma of sieve theory: statement

The statement is for a `BoundingSieve` of Mathlib. It uses definitions from Mathlib only.

Notation in the comments: `X` is `totalMass`, `P` is `prodPrimes`, `g` is `nu`,
`V = ∏ p ∣ P, (1 - g p)` and `s = log D / log z`.

Reference: J. Friedlander and H. Iwaniec, *Opera de Cribro*, Corollary 6.10, as
D. R. Heath-Brown and X. Li quote it in *Almost prime triples and Chen's theorem*,
arXiv:1504.00533, Section 2.2. That text gives the error factor as `1 + O(exp (-s))`.
This statement gives the constant. That text has the range `s ≥ 1`. This statement covers
`s ≥ 9 * κ + 1` only.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The fundamental lemma of sieve theory with an explicit error factor.

Let all primes of `P` be below `z`. Let the sieve have dimension `κ` with constant `K`: for
all `2 ≤ w ≤ y`, the product of `(1 - g p)⁻¹` over the primes `p ∣ P` with `w ≤ p < y` is at
most `K (log y / log w) ^ κ`. Let `s = log D / log z ≥ 9 κ + 1`. Then the sifted sum differs
from `X V` by at most `X V exp (9 κ - s) K ^ 10` plus the sum of `|rem d|` over the
`d ∣ P` with `d < D`. -/
def FundamentalLemma : Prop :=
  ∀ (S : BoundingSieve) (κ K z D : ℝ),
    0 ≤ S.totalMass → 0 < κ → 1 ≤ K → 2 ≤ z → 0 < D →
    (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
    (∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
          (1 - S.nu p)⁻¹ ≤
        K * (Real.log y / Real.log w) ^ κ) →
    9 * κ + 1 ≤ Real.log D / Real.log z →
    S.siftedSum ≤
        S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
            (1 + Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) +
          ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d| ∧
      S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
            (1 - Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) -
          ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d| ≤
        S.siftedSum

end Challenge
