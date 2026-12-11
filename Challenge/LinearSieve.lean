/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.SelbergSieve

/-!
# The linear sieve of Jurkat and Richert: statement

The statement is for a `BoundingSieve` of Mathlib. It uses definitions from Mathlib only.
This project does not prove the statement yet.

Notation in the comments: `X` is `totalMass`, `P` is `prodPrimes`, `g` is `nu`,
`V = ∏ p ∣ P, (1 - g p)` and `s = log D / log z`.

## Sources

* D. R. Heath-Brown and X. Li, *Almost prime triples and Chen's theorem*, arXiv:1504.00533,
  Section 2.1. That text quotes Theorem 11.12 of J. Friedlander and H. Iwaniec, *Opera de
  Cribro*. The hypothesis, the ranges `s ≥ 1` and `s ≥ 2` and the error term
  `O_L ((log D) ^ (-1 / 6))` of this file come from that text.
* D. R. Heath-Brown, *Lectures on sieves*, arXiv:math/0209360, Theorem 5.1 and
  Corollary 5.1. That text has the hypothesis `∑ w ≤ p < z, g p * log p ≤ log (z / w) + O(1)`
  and the error term `O (exp (-s) * (log D) ^ (-1 / 3))`. A. Calzado, INTEGERS 26 (2026),
  A117, Lemma 5, repeats that form.

The two error terms differ. This file states the weaker error term. The first source
takes sieve weights with support in `d ≤ D`. The second source sums the remainder over
`d < D`. This file sums over `d ≤ D`, which is the weaker statement.

This file assumes the product bound for all `2 ≤ w ≤ y`. That hypothesis is at least as
strong as the hypothesis of the first source.
-/

@[expose] public noncomputable section

namespace Challenge

/-- `F` and `f` are the upper and lower functions of the linear sieve. They are the
continuous solutions on `(0, ∞)` of `(s F s)' = f (s - 1)` for `s > 3` and
`(s f s)' = F (s - 1)` for `s > 2`, with `F s = 2 e ^ γ / s` for `s ≤ 3` and `f s = 0` for
`s ≤ 2`. -/
def IsLinearSievePair (F f : ℝ → ℝ) : Prop :=
  ContinuousOn F (Set.Ioi 0) ∧ ContinuousOn f (Set.Ioi 0) ∧
    (∀ s, 0 < s → s ≤ 3 → F s = 2 * Real.exp Real.eulerMascheroniConstant / s) ∧
    (∀ s, 0 < s → s ≤ 2 → f s = 0) ∧
    (∀ s, 3 < s → HasDerivAt (fun u => u * F u) (f (s - 1)) s) ∧
    (∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s)

/-- The linear sieve of Jurkat and Richert, in the form of Rosser and Iwaniec.

Let all primes of `P` be below `z`. Let the sieve have dimension 1 with constant `L`: for
all `2 ≤ w ≤ y`, the product of `(1 - g p)⁻¹` over the primes `p ∣ P` with `w ≤ p < y` is at
most `(log y / log w) (1 + L / log w)`. Let `R` be the sum of `|rem d|` over the `d ∣ P`
with `d ≤ D`. Then `S ≤ X V (F s + C (log D) ^ (-1 / 6)) + R` for `z ≤ D`, and
`S ≥ X V (f s - C (log D) ^ (-1 / 6)) - R` for `z ^ 2 ≤ D`. The constant `C` depends on
`L` only. -/
def LinearSieve : Prop :=
  ∀ F f : ℝ → ℝ, IsLinearSievePair F f → ∀ L : ℝ, ∃ C : ℝ,
    ∀ (S : BoundingSieve) (z D : ℝ),
      0 ≤ S.totalMass → 2 ≤ z →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      (∀ w y : ℝ, 2 ≤ w → w ≤ y →
        ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
          (1 - S.nu p)⁻¹ ≤
          Real.log y / Real.log w * (1 + L / Real.log w)) →
      (z ≤ D →
        S.siftedSum ≤
          S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
              (F (Real.log D / Real.log z) + C * Real.log D ^ (-(1 / 6) : ℝ)) +
            ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D), |S.rem d|) ∧
      (z ^ 2 ≤ D →
        S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
              (f (Real.log D / Real.log z) - C * Real.log D ^ (-(1 / 6) : ℝ)) -
            ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D), |S.rem d| ≤
          S.siftedSum)

end Challenge
