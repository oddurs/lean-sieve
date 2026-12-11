/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The weight and the iterates of the linear sieve: statements

Two statements about the weight `h` and the functions `f_n` that bound the boundary sums of
the beta sieve with `β = 2`. The definitions `sieveWeight`, `sieveWeightConst` and
`sieveIterate` are in this file. The rest is from Mathlib.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452. Section 2.1 defines `f_n`. Section 2.3 defines `h` and
proves the two bounds on its tail integral with two constants. This file has one constant,
`α`, which is the larger of the two. The bound `f_n ≤ 2 e ^ 2 α ^ (n - 1) h` is the second
lemma of Section 2.1 with `α` in place of `0.9607`. That text attributes it to Lemma 9.7 of
M. B. Nathanson, *Additive Number Theory: The Classical Bases*. This project did not read that
book.

In the text, `f_n` has the domain `s ≥ 1` for odd `n` and `s ≥ 2` for even `n`. Here each
`f_n` is a function on `ℝ`, and the statements are about `s > 0`.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The weight `h`: `h s = e ^ (-2)` for `s ≤ 2`, `h s = e ^ (-s)` for `2 ≤ s ≤ 3` and
`h s = 3 e ^ (-s) / s` for `s ≥ 3`. -/
def sieveWeight (s : ℝ) : ℝ := Real.exp (-max s 2) * (3 / max s 3)

/-- The constant `α`: `e ^ 2 / 2` times the integral of `h (t - 1)` over `t > 2`. Its value
is `0.96068...`. -/
def sieveWeightConst : ℝ := Real.exp 2 * (∫ t in Set.Ioi (2 : ℝ), sieveWeight (t - 1)) / 2

/-- The functions `f_n` for `n ≥ 1`. `s f_1 (s) = 3 - s` for `0 < s ≤ 3`, and `f_1 (s) = 0` for
`s ≥ 3`. For `n ≥ 2`, `s f_n (s)` is the integral of `f_(n-1) (t - 1)` over `t > max s c`, with
`c = 2` for even `n` and `c = 3` for odd `n`. The function `sieveIterate 0` is zero and has no
meaning. -/
def sieveIterate : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun s => (3 - min s 3) / s
  | n + 2 => fun s =>
    (∫ t in Set.Ioi (max s (if Even (n + 2) then 2 else 3)), sieveIterate (n + 1) (t - 1)) / s

/-- The bounds on the weight `h` and the value of `α`.

With `H s` the integral of `h (t - 1)` over `t > s`: `H s ≤ α s h s` for `s ≥ 2`, and
`H 3 ≤ α s h s` for `1 ≤ s ≤ 3`. Also `24 / 25 < α < 961 / 1000`, and
`h (s - 1) ≤ (4 e / 3) h s` for `s ≥ 2`.

An integral of a function that is not integrable is 0 in Lean. The bound `24 / 25 < α` shows
that `h (t - 1)` is integrable over `t > 2`, so no integral of the statement has that value. -/
def LinearSieveWeight : Prop :=
  (∀ s : ℝ, 2 ≤ s →
    ∫ t in Set.Ioi s, sieveWeight (t - 1) ≤ sieveWeightConst * (s * sieveWeight s)) ∧
  (∀ s : ℝ, 1 ≤ s → s ≤ 3 →
    ∫ t in Set.Ioi (3 : ℝ), sieveWeight (t - 1) ≤ sieveWeightConst * (s * sieveWeight s)) ∧
  24 / 25 < sieveWeightConst ∧ sieveWeightConst < 961 / 1000 ∧
  ∀ s : ℝ, 2 ≤ s → sieveWeight (s - 1) ≤ 4 * Real.exp 1 / 3 * sieveWeight s

/-- The functions `f_n` are continuous, nonnegative and antitone on `(0, ∞)`, and
`f_n ≤ 2 e ^ 2 α ^ (n - 1) h`.

For each `n ≥ 1`, with `d = 2` for even `n` and `d = 1` for odd `n`: `f_n (t - 1)` is
integrable over `t > d + 1`, and `f_n (s) ≤ 2 e ^ 2 α ^ (n - 1) h (s)` for `s ≥ d`. The
integral in the definition of `f_(n+1)` is over a subset of `t > d + 1`, so it is the integral
of an integrable function. -/
def LinearSieveIterates : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ContinuousOn (sieveIterate n) (Set.Ioi 0) ∧ (∀ s : ℝ, 0 < s → 0 ≤ sieveIterate n s) ∧
    AntitoneOn (sieveIterate n) (Set.Ioi 0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => sieveIterate n (t - 1))
      (Set.Ioi ((if Even n then 2 else 1) + 1)) ∧
    ∀ s : ℝ, (if Even n then 2 else 1) ≤ s →
      sieveIterate n s ≤ 2 * Real.exp 2 * sieveWeightConst ^ (n - 1) * sieveWeight s

end Challenge
