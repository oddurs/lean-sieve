/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.LinearSieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linear sieve functions: statements

Two statements about the pairs `(F, f)` of `Challenge.IsLinearSievePair`. The statements use
that definition and definitions from Mathlib only.

The statements were written for the plan of this project. No text was compared with them.
The closed form of `f` on `[2, 4]` is the first step of the method of steps for the system.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The linear sieve functions exist, and the conditions determine them on `(0, ∞)`.

A linear sieve pair exists. Two linear sieve pairs agree at each `s > 0`. For a linear sieve
pair, `f s = 2 e ^ γ log (s - 1) / s` for `2 ≤ s ≤ 4`. -/
def LinearSieveFunctions : Prop :=
  (∃ F f : ℝ → ℝ, IsLinearSievePair F f) ∧
    (∀ F₁ f₁ F₂ f₂ : ℝ → ℝ, IsLinearSievePair F₁ f₁ → IsLinearSievePair F₂ f₂ →
      ∀ s : ℝ, 0 < s → F₁ s = F₂ s ∧ f₁ s = f₂ s) ∧
    ∀ F f : ℝ → ℝ, IsLinearSievePair F f → ∀ s : ℝ, 2 ≤ s → s ≤ 4 →
      f s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s

/-- The linear sieve functions are monotone, and `f < F`.

For a linear sieve pair: `s (s - 1) (F s - f s)` is the integral of `x (F x - f x)` over
`[s - 1, s]` for `s ≥ 2`. For `s > 0`, `0 ≤ f s < F s`. On `(0, ∞)`, `F` is antitone and `f`
is monotone. -/
def LinearSieveMonotone : Prop :=
  ∀ F f : ℝ → ℝ, IsLinearSievePair F f →
    (∀ s : ℝ, 2 ≤ s → s * (s - 1) * (F s - f s) = ∫ x in (s - 1)..s, x * (F x - f x)) ∧
    (∀ s : ℝ, 0 < s → 0 ≤ f s ∧ f s < F s) ∧
    AntitoneOn F (Set.Ioi 0) ∧ MonotoneOn f (Set.Ioi 0)

end Challenge
