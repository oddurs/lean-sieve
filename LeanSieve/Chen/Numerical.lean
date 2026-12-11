/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The numerical inequality of Chen's argument

The switching step of Chen's argument counts the products `p₁ * p₂ * p₃ ≤ N` of primes with
`N ^ (1 / 8) ≤ p₁ < N ^ (1 / 3) ≤ p₂ ≤ p₃`. The count is asymptotic to `c * N / log N` with

`c = ∫ β in 1/8..1/3, log (2 - 3 * β) / (β * (1 - β))`.

The argument gives a positive constant if and only if `c < log (3 / 2)`. The value of `c` is
`0.36308...`, and `log (3 / 2) = 0.40546...`.

## Main results

* `log_le_logUpper`: `log x ≤ 4 / 3 * (x - 1) / (x + 1) + (x ^ 2 - 1) / (6 * x)` for `1 ≤ x`.
* `integral_tripleDensity_lt`: `c < 37 / 100`.
* `log_three_halves_gt`: `81 / 200 < log (3 / 2)`.
* `integral_tripleDensity_lt_log`: `c < log (3 / 2)`.
* `log_sub_integral_tripleDensity_gt`: `7 / 200 < log (3 / 2) - c`.

## Method

The integrand is nonnegative and antitone on `[1 / 8, 1 / 3]`. The proof divides the interval
into 80 equal parts. On each part the integrand is at most its value at the left endpoint. The
bound `log_le_logUpper` replaces the logarithm at that endpoint by a rational number. The sum
of the 80 rational bounds is less than `37 / 100`. The proof does not use interval arithmetic
and does not use `native_decide`.

The bound `log_le_logUpper` comes from the series
`log x = 2 * ∑ t ^ (2 * k + 1) / (2 * k + 1)` with `t = (x - 1) / (x + 1)`. Each term after the
first is at most `t ^ (2 * k + 1) / 3`.

The integral `c` and the bound `c < 0.363084` are Lemma 52 of M. Bordignon, D. R. Johnston and
V. Starichkova, *An explicit version of Chen's theorem and the linear sieve*,
arXiv:2207.09452. That paper follows Chapter 10 of M. B. Nathanson, *Additive Number Theory:
The Classical Bases*. The proofs in this file do not follow a source.
-/

@[expose] public section

namespace LeanSieve.Chen

open Real Set intervalIntegral

/-- A rational upper bound for the logarithm on `[1, ∞)`. -/
noncomputable def logUpper (x : ℝ) : ℝ := 4 / 3 * (x - 1) / (x + 1) + (x ^ 2 - 1) / (6 * x)

theorem logUpper_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logUpper x := by
  have h1 : 0 ≤ x - 1 := by linarith
  have h2 : 0 ≤ x ^ 2 - 1 := by nlinarith
  unfold logUpper
  positivity

/-- The logarithm is at most `logUpper` on `[1, ∞)`. The error is `O((x - 1) ^ 5)`. -/
theorem log_le_logUpper {x : ℝ} (hx : 1 ≤ x) : log x ≤ logUpper x := by
  have hx1 : 0 ≤ x - 1 := by linarith
  have hx2 : 0 < x + 1 := by linarith
  set t := (x - 1) / (x + 1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hx2]
    linarith
  have ht2 : t ^ 2 < 1 := by nlinarith
  have h1 : HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1)) (log x) := by
    have h := hasSum_log_one_add hx1
    rwa [show x - 1 + 2 = x + 1 by ring, show 1 + (x - 1) = x by ring] at h
  have h2 : HasSum (fun k : ℕ => 2 / 3 * t * (t ^ 2) ^ k + if k = 0 then 4 / 3 * t else 0)
      (2 / 3 * t * (1 - t ^ 2)⁻¹ + 4 / 3 * t) :=
    ((hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left _).add (hasSum_ite_eq 0 _)
  have hle : log x ≤ 2 / 3 * t * (1 - t ^ 2)⁻¹ + 4 / 3 * t := by
    refine hasSum_le (fun k => ?_) h1 h2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by rw [pow_succ, pow_mul, mul_comm]
      have hnn : 0 ≤ t * (t ^ 2) ^ k := by positivity
      have hdiv : (1 : ℝ) / (2 * k + 1) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [hpow]
      simp only [hk.ne', ↓reduceIte, add_zero]
      nlinarith
  have hsq : 1 - t ^ 2 = 4 * x / (x + 1) ^ 2 := by
    rw [ht]
    field_simp
    ring
  have hx0 : x ≠ 0 := by positivity
  refine hle.trans (le_of_eq ?_)
  rw [hsq, ht, logUpper]
  field_simp
  ring

/-- The density of the products of three primes in Chen's argument. -/
noncomputable def tripleDensity (β : ℝ) : ℝ := log (2 - 3 * β) / (β * (1 - β))

theorem continuousOn_tripleDensity : ContinuousOn tripleDensity (Icc (1 / 8) (1 / 3)) := by
  unfold tripleDensity
  refine ContinuousOn.div (ContinuousOn.log (by fun_prop) fun β hβ => ?_) (by fun_prop)
    fun β hβ => ?_
  · have := hβ.2
    linarith
  · have h1 := hβ.1
    have h2 := hβ.2
    have : 0 < β * (1 - β) := mul_pos (by linarith) (by linarith)
    exact this.ne'

theorem tripleDensity_nonneg {β : ℝ} (h1 : 1 / 8 ≤ β) (h2 : β ≤ 1 / 3) :
    0 ≤ tripleDensity β :=
  div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))

/-- The function `tripleDensity` is antitone on `[1 / 8, 1 / 3]`. -/
theorem tripleDensity_antitoneOn : AntitoneOn tripleDensity (Icc (1 / 8) (1 / 3)) := by
  intro a ha b hb hab
  have ha1 := ha.1
  have hb2 := hb.2
  unfold tripleDensity
  have h1 : log (2 - 3 * b) ≤ log (2 - 3 * a) := log_le_log (by linarith) (by linarith)
  have h2 : 0 ≤ log (2 - 3 * b) := log_nonneg (by linarith)
  have h3 : a * (1 - a) ≤ b * (1 - b) := by nlinarith
  have h4 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
  exact div_le_div₀ (h2.trans h1) h1 h4 h3

/-- A rational bound for `tripleDensity` to the right of a point `a`. -/
theorem tripleDensity_le {a β : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ β) (hβ : β ≤ 1 / 3) :
    tripleDensity β ≤ logUpper (2 - 3 * a) / (a * (1 - a)) := by
  refine (tripleDensity_antitoneOn ⟨ha, hab.trans hβ⟩ ⟨ha.trans hab, hβ⟩ hab).trans ?_
  have h4 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
  unfold tripleDensity
  gcongr
  exact log_le_logUpper (by linarith)

/-- The integral of `tripleDensity` over `[1 / 8, 1 / 3]` is less than `37 / 100`. The value is
`0.36308...`. -/
theorem integral_tripleDensity_lt :
    ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β)) < 37 / 100 := by
  set a : ℕ → ℝ := fun k => 1 / 8 + k / 384 with ha
  have ha0 : ∀ k : ℕ, 1 / 8 ≤ a k := fun k => by
    have : (0 : ℝ) ≤ k / 384 := by positivity
    simp only [ha]
    linarith
  have ha1 : ∀ k : ℕ, a k ≤ a (k + 1) := fun k => by
    simp only [ha]
    push_cast
    linarith
  have ha2 : ∀ k : ℕ, k < 80 → a (k + 1) ≤ 1 / 3 := fun k hk => by
    have : ((k + 1 : ℕ) : ℝ) ≤ 80 := by exact_mod_cast hk
    simp only [ha]
    linarith
  have hint : ∀ k : ℕ, k < 80 → IntervalIntegrable tripleDensity MeasureTheory.volume
      (a k) (a (k + 1)) := fun k hk =>
    (continuousOn_tripleDensity.mono (by
      rw [uIcc_of_le (ha1 k)]
      exact Icc_subset_Icc (ha0 k) (ha2 k hk))).intervalIntegrable
  have hpiece : ∀ k ∈ Finset.range 80, ∫ β in a k..a (k + 1), tripleDensity β ≤
      1 / 384 * (logUpper (2 - 3 * a k) / (a k * (1 - a k))) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have h := integral_mono_on (ha1 k) (hint k hk')
      (intervalIntegrable_const (μ := MeasureTheory.volume)
        (c := logUpper (2 - 3 * a k) / (a k * (1 - a k))))
      fun β hβ => tripleDensity_le (ha0 k) hβ.1 (hβ.2.trans (ha2 k hk'))
    rw [integral_const, smul_eq_mul] at h
    have hstep : a (k + 1) - a k = 1 / 384 := by
      simp only [ha]
      push_cast
      ring
    rwa [hstep] at h
  have hsum := sum_integral_adjacent_intervals hint
  have h0 : a 0 = 1 / 8 := by simp [ha]
  have h80 : a 80 = 1 / 3 := by
    simp only [ha]
    norm_num
  rw [h0, h80] at hsum
  change ∫ β in (1 / 8 : ℝ)..1 / 3, tripleDensity β < 37 / 100
  rw [← hsum]
  refine (Finset.sum_le_sum hpiece).trans_lt ?_
  simp only [ha, logUpper, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- A lower bound for `log (3 / 2)`. The value is `0.40546...`. -/
theorem log_three_halves_gt : 81 / 200 < log (3 / 2 : ℝ) := by
  have h : log (3 / 2 : ℝ) =
      log (1 + 1 / 8) + log (1 + 1 / 9) + log (1 + 1 / 10) + log (1 + 1 / 11) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num),
      ← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h8 := lt_log_one_add_of_pos (x := 1 / 8) (by norm_num)
  have h9 := lt_log_one_add_of_pos (x := 1 / 9) (by norm_num)
  have h10 := lt_log_one_add_of_pos (x := 1 / 10) (by norm_num)
  have h11 := lt_log_one_add_of_pos (x := 1 / 11) (by norm_num)
  rw [h]
  norm_num at h8 h9 h10 h11
  linarith

/-- The numerical inequality of Chen's argument. -/
theorem integral_tripleDensity_lt_log :
    ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β)) < log (3 / 2) :=
  integral_tripleDensity_lt.trans ((by norm_num : (37 / 100 : ℝ) < 81 / 200).trans
    log_three_halves_gt)

/-- The numerical inequality of Chen's argument, with a margin. The value of the difference is
`0.04238...`. -/
theorem log_sub_integral_tripleDensity_gt :
    7 / 200 < log (3 / 2) - ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β)) := by
  linarith [integral_tripleDensity_lt, log_three_halves_gt]

end LeanSieve.Chen
