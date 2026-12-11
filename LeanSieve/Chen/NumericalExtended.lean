/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Numerical
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numerical inequality of Chen's argument with `y = N ^ (3 / 10)`

`LeanSieve.Chen.chen_weighted_inequality_three` has two classes of products of three primes.
Take `z = N ^ (1 / 8)` and `y = N ^ (3 / 10)`. The switching step counts the products
`p₁ * p₂ * p₃ ≤ N` of each class.

* The class `z ≤ p₁ < y ≤ p₂ ≤ p₃` has about `J₁₂ * N / log N` members, with
  `J₁₂ = ∫ t in 1/8..3/10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))`.
* The class `y ≤ p₁ ≤ p₂ ≤ p₃` has about `J₀₃ * N / log N` members, with
  `J₀₃ = ∫ t in 3/10..1/3, log ((1 - 2 * t) / t) / (t * (1 - t))`.

In each integral `p₁ = N ^ t`. For `p₂ = N ^ u` the inner integral of `1 / (u * (1 - t - u))`
has the primitive `log (u / (1 - t - u)) / (1 - t)`. The upper limit is `u = (1 - t) / 2`. The
lower limit is `u = 3 / 10` for the first class and `u = t` for the second class.

The weighted inequality has the factor `1 / 2` on the first class and the factor 1 on the
second class. The argument gives a positive constant if and only if `J₁₂ + 2 * J₀₃ < log 2`.
The values are `J₁₂ = 0.548480...`, `J₀₃ = 0.022666...` and `log 2 = 0.693147...`. The margin is
`0.099334...`. The margin of `LeanSieve.Chen.log_sub_integral_tripleDensity_gt` is `0.04238...`.

## Main results

* `integral_le_sum_of_antitoneOn`: the left Riemann sum bounds the integral of an antitone
  function from above.
* `integral_mixedDensity_lt`: `J₁₂ < 687 / 1250`.
* `integral_threeDensity_lt`: `J₀₃ < 2303 / 100000`.
* `integral_mixedDensity_add_lt_log`: `J₁₂ + 2 * J₀₃ < log 2`.
* `log_two_sub_integral_gt`: `487 / 5000 < log 2 - (J₁₂ + 2 * J₀₃)`.

## Method

The method is the method of `LeanSieve.Chen.integral_tripleDensity_lt`. Each integrand is
nonnegative and antitone. The proof divides `[1 / 8, 3 / 10]` into 560 equal parts and
`[3 / 10, 1 / 3]` into 64 equal parts. On each part the integrand is at most its value at the
left endpoint. The bound `log_le_logUpper` replaces the logarithm at that endpoint by a
rational number. The sums of the rational bounds are `0.549592...` and `0.023023...`. The
proof does not use interval arithmetic and does not use `native_decide`.

The two integrals were derived for this file. The proofs do not follow a source.
-/

@[expose] public section

namespace LeanSieve.Chen

open Real Set intervalIntegral MeasureTheory

/-- The left Riemann sum with `n` equal parts bounds the integral of an antitone function
from above. -/
theorem integral_le_sum_of_antitoneOn {g : ℝ → ℝ} {a h : ℝ} (n : ℕ) (hh : 0 ≤ h)
    (hg : AntitoneOn g (Icc a (a + n * h))) :
    ∫ t in a..a + n * h, g t ≤ h * ∑ k ∈ Finset.range n, g (a + k * h) := by
  have hx0 : ∀ k : ℕ, a ≤ a + k * h := fun k => by
    have : 0 ≤ (k : ℝ) * h := by positivity
    linarith
  have hx1 : ∀ k : ℕ, a + k * h ≤ a + (k + 1 : ℕ) * h := fun k => by
    push_cast
    linarith
  have hx2 : ∀ k : ℕ, k ≤ n → a + k * h ≤ a + n * h := fun k hk => by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    gcongr
  have hint : ∀ k : ℕ, k < n →
      IntervalIntegrable g volume (a + k * h) (a + (k + 1 : ℕ) * h) := fun k hk =>
    (hg.mono (by
      rw [uIcc_of_le (hx1 k)]
      exact Icc_subset_Icc (hx0 k) (hx2 (k + 1) hk))).intervalIntegrable
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ t in (a + k * h)..(a + (k + 1 : ℕ) * h), g t ≤ h * g (a + k * h) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have h1 := integral_mono_on (hx1 k) (hint k hk')
      (intervalIntegrable_const (μ := volume) (c := g (a + k * h)))
      fun t ht => hg ⟨hx0 k, hx2 k hk'.le⟩ ⟨(hx0 k).trans ht.1, ht.2.trans (hx2 (k + 1) hk')⟩ ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hstep : a + (k + 1 : ℕ) * h - (a + k * h) = h := by
      push_cast
      ring
    rwa [hstep] at h1
  have hsum := sum_integral_adjacent_intervals (a := fun k : ℕ => a + k * h) hint
  simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum hpiece

/-- The density of the products `p₁ * p₂ * p₃` with `p₁ < N ^ (3 / 10) ≤ p₂ ≤ p₃`. -/
noncomputable def mixedDensity (t : ℝ) : ℝ := log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))

/-- The density of the products `p₁ * p₂ * p₃` with `N ^ (3 / 10) ≤ p₁ ≤ p₂ ≤ p₃`. -/
noncomputable def threeDensity (t : ℝ) : ℝ := log ((1 - 2 * t) / t) / (t * (1 - t))

/-- The function `mixedDensity` is antitone on `[1 / 8, 3 / 10]`. -/
theorem mixedDensity_antitoneOn : AntitoneOn mixedDensity (Icc (1 / 8) (3 / 10)) := by
  intro a ha b hb hab
  have ha1 := ha.1
  have hb2 := hb.2
  unfold mixedDensity
  have h0 : 1 ≤ (1 - b - 3 / 10) / (3 / 10) := by linarith
  have h1 : log ((1 - b - 3 / 10) / (3 / 10)) ≤ log ((1 - a - 3 / 10) / (3 / 10)) :=
    log_le_log (by linarith) (by linarith)
  have h2 : 0 ≤ log ((1 - b - 3 / 10) / (3 / 10)) := log_nonneg h0
  have h3 : a * (1 - a) ≤ b * (1 - b) := by nlinarith
  have h4 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
  exact div_le_div₀ (h2.trans h1) h1 h4 h3

/-- The function `threeDensity` is antitone on `[3 / 10, 1 / 3]`. -/
theorem threeDensity_antitoneOn : AntitoneOn threeDensity (Icc (3 / 10) (1 / 3)) := by
  intro a ha b hb hab
  have ha1 := ha.1
  have hb2 := hb.2
  unfold threeDensity
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h0 : 1 ≤ (1 - 2 * b) / b := (one_le_div hb0).2 (by linarith)
  have h1 : log ((1 - 2 * b) / b) ≤ log ((1 - 2 * a) / a) :=
    log_le_log (by linarith) (div_le_div₀ (by linarith) (by linarith) ha0 hab)
  have h2 : 0 ≤ log ((1 - 2 * b) / b) := log_nonneg h0
  have h3 : a * (1 - a) ≤ b * (1 - b) := by nlinarith
  have h4 : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  exact div_le_div₀ (h2.trans h1) h1 h4 h3

/-- A rational bound for `mixedDensity`. -/
theorem mixedDensity_le {a : ℝ} (ha : 1 / 8 ≤ a) (ha' : a ≤ 3 / 10) :
    mixedDensity a ≤ logUpper ((1 - a - 3 / 10) / (3 / 10)) / (a * (1 - a)) := by
  have h4 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
  unfold mixedDensity
  gcongr
  exact log_le_logUpper (by linarith)

/-- A rational bound for `threeDensity`. -/
theorem threeDensity_le {a : ℝ} (ha : 3 / 10 ≤ a) (ha' : a ≤ 1 / 3) :
    threeDensity a ≤ logUpper ((1 - 2 * a) / a) / (a * (1 - a)) := by
  have ha0 : 0 < a := by linarith
  have h4 : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  unfold threeDensity
  gcongr
  exact log_le_logUpper ((one_le_div ha0).2 (by linarith))

/-- The integral `J₁₂` is less than `687 / 1250`. The value is `0.548480...`. -/
theorem integral_mixedDensity_lt :
    ∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t)) <
      687 / 1250 := by
  have hend : (3 / 10 : ℝ) = 1 / 8 + (560 : ℕ) * (1 / 3200) := by norm_num
  have h := integral_le_sum_of_antitoneOn (a := 1 / 8) (h := 1 / 3200) 560 (by norm_num)
    (by rw [← hend]; exact mixedDensity_antitoneOn)
  rw [← hend] at h
  have hle : ∀ k ∈ Finset.range 560, mixedDensity (1 / 8 + k * (1 / 3200)) ≤
      logUpper ((1 - (1 / 8 + k * (1 / 3200)) - 3 / 10) / (3 / 10)) /
        ((1 / 8 + k * (1 / 3200)) * (1 - (1 / 8 + k * (1 / 3200)))) := fun k hk => by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (k : ℝ) ≤ 560 := by exact_mod_cast (Finset.mem_range.1 hk).le
    exact mixedDensity_le (by linarith) (by linarith)
  change ∫ t in (1 / 8 : ℝ)..3 / 10, mixedDensity t < 687 / 1250
  refine (h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by norm_num))).trans_lt ?_
  simp only [logUpper]
  norm_num

/-- The integral `J₀₃` is less than `2303 / 100000`. The value is `0.022666...`. -/
theorem integral_threeDensity_lt :
    ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t)) < 2303 / 100000 := by
  have hend : (1 / 3 : ℝ) = 3 / 10 + (64 : ℕ) * (1 / 1920) := by norm_num
  have h := integral_le_sum_of_antitoneOn (a := 3 / 10) (h := 1 / 1920) 64 (by norm_num)
    (by rw [← hend]; exact threeDensity_antitoneOn)
  rw [← hend] at h
  have hle : ∀ k ∈ Finset.range 64, threeDensity (3 / 10 + k * (1 / 1920)) ≤
      logUpper ((1 - 2 * (3 / 10 + k * (1 / 1920))) / (3 / 10 + k * (1 / 1920))) /
        ((3 / 10 + k * (1 / 1920)) * (1 - (3 / 10 + k * (1 / 1920)))) := fun k hk => by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (k : ℝ) ≤ 64 := by exact_mod_cast (Finset.mem_range.1 hk).le
    exact threeDensity_le (by linarith) (by linarith)
  change ∫ t in (3 / 10 : ℝ)..1 / 3, threeDensity t < 2303 / 100000
  refine (h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by norm_num))).trans_lt ?_
  simp only [logUpper]
  norm_num

/-- The numerical inequality of Chen's argument with `y = N ^ (3 / 10)`, with a margin. The
value of the difference is `0.099334...`. -/
theorem log_two_sub_integral_gt :
    487 / 5000 < log 2 -
      ((∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))) +
        2 * ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t))) := by
  have h1 := integral_mixedDensity_lt
  have h2 := integral_threeDensity_lt
  have h3 := log_two_gt_d9
  norm_num at h3
  linarith

/-- The numerical inequality of Chen's argument with `y = N ^ (3 / 10)`. -/
theorem integral_mixedDensity_add_lt_log :
    (∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))) +
      2 * ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t)) < log 2 := by
  linarith [log_two_sub_integral_gt]

end LeanSieve.Chen
