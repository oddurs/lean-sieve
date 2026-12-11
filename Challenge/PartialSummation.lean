/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Partial summation over the sifting primes: statement

The statement uses definitions from Mathlib only.

Notation in the comments: `S` is a finite set of natural numbers in `[a, z)`, and `V u` is
the product of `1 - g q` over the `q ∈ S` with `q < u`. So `V z` is the product over `S`.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452, Section 2.4, uses the first part in the proof of its
lemma on `T_n (D, z)`. M. Bordignon, arXiv:2007.08774, Section 3, states it without a proof
for a continuous increasing function, with `S` the primes in `[w, z)`. Both texts take it from
Lemma 9.8 of M. B. Nathanson, *Additive Number Theory: The Classical Bases*. This project did
not read that book. The second part is the first part after the substitution
`t = log D / log u`, and it was written for this project.
-/

@[expose] public noncomputable section

namespace Challenge

/-- Partial summation for a sieve of dimension 1, with an upper bound for `V` only.

Let `1 < a ≤ z`, let each member of `S` be in `[a, z)`, and let `g p ≤ 1` for `p ∈ S`. Let
`V u ≤ K V z (log z / log u)` for `a ≤ u ≤ z`.

* Let `φ` be monotone and nonnegative on `[a, z]`. Then the sum of `g p * V p * φ p` over
  `p ∈ S` is at most
  `V z ((K - 1) φ z + K ∫ φ u * log z / (u (log u) ^ 2))`, with the integral over `[a, z]`.
* Let `1 < D`, and let `Φ` be antitone, continuous and nonnegative on
  `[log D / log z - 1, log D / log a - 1]`. Then the sum of
  `g p * V p * Φ (log D / log p - 1)` over `p ∈ S` is at most
  `V z ((K - 1) Φ (s - 1) + K (log z / log D) ∫ Φ (t - 1))`, with `s = log D / log z` and
  the integral over `[s, log D / log a]`. -/
def SievePartialSummation : Prop :=
  ∀ (S : Finset ℕ) (g : ℕ → ℝ) (a z K : ℝ), 1 < a → a ≤ z →
    (∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < z) → (∀ p ∈ S, g p ≤ 1) →
    (∀ u ∈ Set.Icc a z, ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
      K * (∏ q ∈ S, (1 - g q)) * (Real.log z / Real.log u)) →
    (∀ φ : ℝ → ℝ, MonotoneOn φ (Set.Icc a z) → (∀ u ∈ Set.Icc a z, 0 ≤ φ u) →
      ∑ p ∈ S, g p * (∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q)) * φ p ≤
        (∏ q ∈ S, (1 - g q)) * ((K - 1) * φ z +
          K * ∫ u in a..z, φ u * (Real.log z / (u * Real.log u ^ 2)))) ∧
    ∀ (D : ℝ) (Φ : ℝ → ℝ), 1 < D →
      AntitoneOn Φ (Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1)) →
      ContinuousOn Φ (Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1)) →
      (∀ t ∈ Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1), 0 ≤ Φ t) →
      ∑ p ∈ S, g p * (∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q)) *
          Φ (Real.log D / Real.log p - 1) ≤
        (∏ q ∈ S, (1 - g q)) * ((K - 1) * Φ (Real.log D / Real.log z - 1) +
          K * (Real.log z / Real.log D) *
            ∫ t in (Real.log D / Real.log z)..(Real.log D / Real.log a), Φ (t - 1))

end Challenge
