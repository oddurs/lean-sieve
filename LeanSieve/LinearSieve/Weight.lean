/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The weight of the linear sieve induction

The induction that proves the linear sieve compares each term with the weight

* `weight s = exp (-2)` for `s ≤ 2`,
* `weight s = exp (-s)` for `2 ≤ s ≤ 3`,
* `weight s = 3 * exp (-s) / s` for `3 ≤ s`.

The source defines the weight for `1 ≤ s` only. The tail integral of the weight is
`weightTail s = ∫ t in Ioi s, weight (t - 1)`. The constant is
`weightConst = exp 2 * weightTail 2 / 2`. Its value is `0.96068...`.

## Main results

* `weight_sub_one_le`: `weight (s - 1) ≤ 4 * exp 1 / 3 * weight s` for `2 ≤ s`.
* `weightConst_lt`, `weightConst_gt`: `24 / 25 < weightConst < 961 / 1000`.
* `weightTail_le`: `weightTail s ≤ weightConst * (s * weight s)` for `2 ≤ s`.
* `weightTail_three_le`: `weightTail 3 ≤ weightConst * (s * weight s)` for `1 ≤ s ≤ 3`.
* `integral_Ioi_three_exp_neg_div_le`, `le_integral_Ioi_three_exp_neg_div`:
  `exp (-3) * (6 / 23) ≤ ∫ t in Ioi 3, exp (-t) / t ≤ exp (-3) * (26 / 99)`.

## Method

The weight, the tail integral, the constant and the two bounds on `weightTail` are in
Section 2.3 of M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of
Chen's theorem and the linear sieve*, arXiv:2207.09452. There the weight is `h`, the tail
integral is `H` and the constant is `α`. That text proves the bounds with smaller constants on
parts of the range. This file proves the bounds with the one constant `α`. The first remark
of that section says that Lemma 9.7 of M. B. Nathanson, *Additive Number Theory: The
Classical Bases* uses the bound in this form. This project did not read that book.

The proofs here differ from the text in three places.

* The constant. `α = 1 - exp (-1) / 2 + 3 / 2 * exp 2 * ∫ t in Ioi 3, exp (-t) / t`. The bound
  `exp (-3) / 3` for the integral gives `α ≤ 1` only. The text quotes a decimal value of
  the integral. This file bounds the integral with a rational function `r`: if
  `1 / t ≤ r t - r' t` for `a < t`, then `∫ t in Ioi a, exp (-t) / t ≤ exp (-a) * r a`. The
  functions `r` are two convergents of the continued fraction of the exponential integral.
* The range `2 ≤ s ≤ 3`. The text says that `exp s * H s / s` is decreasing. This file uses
  the inequality `2 - u ≤ (2 + u) * exp (-u)` for `0 ≤ u`.
* The range `3 ≤ s`. This file uses `weight (u + d) ≤ exp (-d) * weight u` for `2 ≤ u` and
  `0 ≤ d`, so `H s ≤ exp (3 - s) * H 3`.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology MeasureTheory

/-! ### The weight -/

/-- The weight `h` of the linear sieve induction. -/
noncomputable def weight (s : ℝ) : ℝ := exp (-max s 2) * (3 / max s 3)

theorem weight_of_le_two {s : ℝ} (hs : s ≤ 2) : weight s = exp (-2) := by
  rw [weight, max_eq_right hs, max_eq_right (by linarith), div_self (by norm_num), mul_one]

theorem weight_of_two_le_of_le_three {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) :
    weight s = exp (-s) := by
  rw [weight, max_eq_left h2, max_eq_right h3, div_self (by norm_num), mul_one]

theorem weight_of_three_le {s : ℝ} (hs : 3 ≤ s) : weight s = 3 * exp (-s) / s := by
  rw [weight, max_eq_left (by linarith), max_eq_left hs]
  ring

theorem max_three_pos (s : ℝ) : 0 < max s 3 := lt_max_of_lt_right three_pos

theorem weight_pos (s : ℝ) : 0 < weight s :=
  mul_pos (exp_pos _) (div_pos three_pos (max_three_pos s))

theorem continuous_weight : Continuous weight :=
  (continuous_exp.comp (continuous_id.max continuous_const).neg).mul
    (continuous_const.div (continuous_id.max continuous_const) fun s => (max_three_pos s).ne')

theorem weight_antitone : Antitone weight := fun a b hab =>
  mul_le_mul (exp_le_exp.2 (neg_le_neg (max_le_max hab le_rfl)))
    (div_le_div_of_nonneg_left (by norm_num) (max_three_pos a) (max_le_max hab le_rfl))
    (div_nonneg (by norm_num) (max_three_pos b).le) (exp_pos _).le

theorem weight_le_exp_neg (s : ℝ) : weight s ≤ exp (-s) := by
  have h1 : exp (-max s 2) ≤ exp (-s) := exp_le_exp.2 (neg_le_neg (le_max_left _ _))
  have h2 : 3 / max s 3 ≤ 1 := (div_le_one (max_three_pos s)).2 (le_max_right _ _)
  calc weight s ≤ exp (-s) * 1 :=
        mul_le_mul h1 h2 (div_nonneg (by norm_num) (max_three_pos s).le) (exp_pos _).le
    _ = exp (-s) := mul_one _

theorem weight_le_one (s : ℝ) : weight s ≤ 1 := by
  have h1 : exp (-max s 2) ≤ 1 := exp_le_one_iff.2 (by linarith [le_max_right s 2])
  have h2 : 3 / max s 3 ≤ 1 := (div_le_one (max_three_pos s)).2 (le_max_right _ _)
  calc weight s ≤ 1 * 1 :=
        mul_le_mul h1 h2 (div_nonneg (by norm_num) (max_three_pos s).le) zero_le_one
    _ = 1 := mul_one 1

/-- A shift to the right by `d` costs the factor `exp (-d)` at most. -/
theorem weight_add_le {u d : ℝ} (hu : 2 ≤ u) (hd : 0 ≤ d) :
    weight (u + d) ≤ exp (-d) * weight u := by
  have h : 3 / max (u + d) 3 ≤ 3 / max u 3 :=
    div_le_div_of_nonneg_left (by norm_num) (max_three_pos u) (max_le_max (by linarith) le_rfl)
  have h1 := mul_le_mul_of_nonneg_left h (mul_pos (exp_pos (-u)) (exp_pos (-d))).le
  rw [weight, weight, max_eq_left hu, max_eq_left (by linarith : 2 ≤ u + d), neg_add, exp_add]
  linarith

/-- The first lemma of Section 2.3 of the source, with the constant `4 * exp 1 / 3` on the
whole range. -/
theorem weight_sub_one_le {s : ℝ} (hs : 2 ≤ s) :
    weight (s - 1) ≤ 4 * exp 1 / 3 * weight s := by
  have he : exp (-(s - 1)) = exp 1 * exp (-s) := by
    rw [← exp_add]
    congr 1
    ring
  have hx := exp_pos (-s)
  have h1 := exp_pos 1
  have hp := mul_pos h1 hx
  rcases le_total s 3 with h3 | h3
  · rw [weight_of_le_two (by linarith), weight_of_two_le_of_le_three hs h3]
    have h2 : exp (-2) ≤ exp 1 * exp (-s) := by
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith)
    linarith
  rcases le_total s 4 with h4 | h4
  · rw [weight_of_two_le_of_le_three (by linarith) (by linarith), weight_of_three_le h3, he,
      show 4 * exp 1 / 3 * (3 * exp (-s) / s) = exp 1 * exp (-s) * 4 / s by ring,
      le_div_iff₀ (by linarith)]
    nlinarith
  · rw [weight_of_three_le (by linarith), weight_of_three_le h3, he,
      show 4 * exp 1 / 3 * (3 * exp (-s) / s) = exp 1 * exp (-s) * 4 / s by ring,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem integrableOn_weight (c : ℝ) : IntegrableOn weight (Ioi c) :=
  (integrableOn_exp_neg_Ioi c).mono' continuous_weight.aestronglyMeasurable
    (ae_of_all _ fun s => by
      rw [norm_eq_abs, abs_of_pos (weight_pos s)]
      exact weight_le_exp_neg s)

/-! ### The exponential integral -/

/-- Lebesgue measure on a half-line is invariant under translation. -/
theorem integral_Ioi_comp_add_right (f : ℝ → ℝ) (a d : ℝ) :
    ∫ t in Ioi a, f (t + d) = ∫ t in Ioi (a + d), f t := by
  calc ∫ t in Ioi a, f (t + d) = ∫ t, (Ioi (a + d)).indicator f (t + d) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        congr 1
        funext t
        simp [indicator]
    _ = ∫ t, (Ioi (a + d)).indicator f t := integral_add_right_eq_self _ d
    _ = ∫ t in Ioi (a + d), f t := MeasureTheory.integral_indicator measurableSet_Ioi

theorem integrableOn_exp_neg_div {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi a) :=
  ((integrableOn_exp_neg_Ioi a).div_const a).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (ha.trans ht))]
      exact div_le_div_of_nonneg_left (exp_pos _).le ha (mem_Ioi.1 ht).le)

/-- The derivative of `-(exp (-t) * r t)`, and its integral over a half-line. -/
theorem integral_Ioi_exp_neg_mul_sub {a : ℝ} {r r' : ℝ → ℝ}
    (hr : ∀ t ∈ Ici a, HasDerivAt r (r' t) t) (hnn : ∀ t ∈ Ioi a, 0 ≤ r t - r' t)
    (h0 : ∀ t ∈ Ioi a, 0 ≤ r t) (h1 : ∀ t ∈ Ioi a, r t ≤ 1) :
    IntegrableOn (fun t => exp (-t) * (r t - r' t)) (Ioi a) ∧
      ∫ t in Ioi a, exp (-t) * (r t - r' t) = exp (-a) * r a := by
  have hg : ∀ t ∈ Ici a, HasDerivAt (fun t => -(exp (-t) * r t))
      (exp (-t) * (r t - r' t)) t := fun t ht => by
    refine (((hasDerivAt_neg t).exp).mul (hr t ht)).neg.congr_deriv ?_
    ring
  have hpos : ∀ t ∈ Ioi a, 0 ≤ exp (-t) * (r t - r' t) := fun t ht =>
    mul_nonneg (exp_pos _).le (hnn t ht)
  have hlim : Tendsto (fun t => -(exp (-t) * r t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => exp (-t) * r t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_exp_neg_atTop_nhds_zero
      · filter_upwards [eventually_gt_atTop a] with t ht
        exact mul_nonneg (exp_pos _).le (h0 t ht)
      · filter_upwards [eventually_gt_atTop a] with t ht
        exact mul_le_of_le_one_right (exp_pos _).le (h1 t ht)
    simpa using h.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hpos hlim]
  ring

/-- An upper bound for the exponential integral from a function `r` with
`1 / t ≤ r t - r' t`. -/
theorem integral_Ioi_exp_neg_div_le {a : ℝ} (ha : 0 < a) {r r' : ℝ → ℝ}
    (hr : ∀ t ∈ Ici a, HasDerivAt r (r' t) t) (hle : ∀ t ∈ Ioi a, 1 / t ≤ r t - r' t)
    (h0 : ∀ t ∈ Ioi a, 0 ≤ r t) (h1 : ∀ t ∈ Ioi a, r t ≤ 1) :
    ∫ t in Ioi a, exp (-t) / t ≤ exp (-a) * r a := by
  obtain ⟨hint, hval⟩ := integral_Ioi_exp_neg_mul_sub hr
    (fun t ht => (one_div_pos.2 (ha.trans ht)).le.trans (hle t ht)) h0 h1
  rw [← hval]
  refine setIntegral_mono_on (integrableOn_exp_neg_div ha) hint measurableSet_Ioi fun t ht => ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hle t ht) (exp_pos _).le

/-- A lower bound for the exponential integral from a function `r` with
`r t - r' t ≤ 1 / t`. -/
theorem le_integral_Ioi_exp_neg_div {a : ℝ} (ha : 0 < a) {r r' : ℝ → ℝ}
    (hr : ∀ t ∈ Ici a, HasDerivAt r (r' t) t) (hle : ∀ t ∈ Ioi a, r t - r' t ≤ 1 / t)
    (hnn : ∀ t ∈ Ioi a, 0 ≤ r t - r' t)
    (h0 : ∀ t ∈ Ioi a, 0 ≤ r t) (h1 : ∀ t ∈ Ioi a, r t ≤ 1) :
    exp (-a) * r a ≤ ∫ t in Ioi a, exp (-t) / t := by
  obtain ⟨hint, hval⟩ := integral_Ioi_exp_neg_mul_sub hr hnn h0 h1
  rw [← hval]
  refine setIntegral_mono_on hint (integrableOn_exp_neg_div ha) measurableSet_Ioi fun t ht => ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hle t ht) (exp_pos _).le

/-- The exponential integral at 3 is at most `exp (-3) * (26 / 99)`. The value is
`exp (-3) * 0.26208...`. -/
theorem integral_Ioi_three_exp_neg_div_le :
    ∫ t in Ioi (3 : ℝ), exp (-t) / t ≤ exp (-3) * (26 / 99) := by
  have hD : ∀ t : ℝ, t ∈ Ici 3 → 0 < t ^ 3 + 6 * t ^ 2 + 6 * t := fun t ht => by
    have : (3 : ℝ) ≤ t := ht
    positivity
  have h := integral_Ioi_exp_neg_div_le (a := 3) three_pos
    (r := fun t => (t ^ 2 + 5 * t + 2) / (t ^ 3 + 6 * t ^ 2 + 6 * t))
    (r' := fun t => ((2 * t + 5) * (t ^ 3 + 6 * t ^ 2 + 6 * t) -
      (t ^ 2 + 5 * t + 2) * (3 * t ^ 2 + 12 * t + 6)) / (t ^ 3 + 6 * t ^ 2 + 6 * t) ^ 2)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · norm_num at h
    linarith
  · have hN : HasDerivAt (fun t : ℝ => t ^ 2 + 5 * t + 2) (2 * t + 5) t := by
      refine (((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul 5)).add_const
        2).congr_deriv ?_
      norm_num
    have hDd : HasDerivAt (fun t : ℝ => t ^ 3 + 6 * t ^ 2 + 6 * t)
        (3 * t ^ 2 + 12 * t + 6) t := by
      refine (((hasDerivAt_pow 3 t).add ((hasDerivAt_pow 2 t).const_mul 6)).add
        ((hasDerivAt_id' t).const_mul 6)).congr_deriv ?_
      norm_num
      ring
    exact hN.div hDd (hD t ht).ne'
  · have hpos := hD t (mem_Ici.2 (mem_Ioi.1 ht).le)
    have ht0 : (0 : ℝ) < t := three_pos.trans ht
    have e : (t ^ 2 + 5 * t + 2) / (t ^ 3 + 6 * t ^ 2 + 6 * t) -
        ((2 * t + 5) * (t ^ 3 + 6 * t ^ 2 + 6 * t) -
          (t ^ 2 + 5 * t + 2) * (3 * t ^ 2 + 12 * t + 6)) / (t ^ 3 + 6 * t ^ 2 + 6 * t) ^ 2 =
        1 / t + 12 / (t ^ 3 + 6 * t ^ 2 + 6 * t) ^ 2 := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ 12 / (t ^ 3 + 6 * t ^ 2 + 6 * t) ^ 2 := by positivity
    linarith
  · have ht0 : (0 : ℝ) < t := three_pos.trans ht
    positivity
  · have ht3 : (3 : ℝ) < t := ht
    rw [div_le_one (hD t (mem_Ici.2 ht3.le))]
    nlinarith [pow_pos (three_pos.trans ht3) 3, mul_pos (three_pos.trans ht3) (sub_pos.2 ht3)]

/-- The exponential integral at 3 is at least `exp (-3) * (6 / 23)`. -/
theorem le_integral_Ioi_three_exp_neg_div :
    exp (-3) * (6 / 23) ≤ ∫ t in Ioi (3 : ℝ), exp (-t) / t := by
  have hD : ∀ t : ℝ, t ∈ Ici 3 → 0 < t ^ 2 + 4 * t + 2 := fun t ht => by
    have : (3 : ℝ) ≤ t := ht
    positivity
  have e : ∀ t : ℝ, t ∈ Ioi 3 → (t + 3) / (t ^ 2 + 4 * t + 2) -
      ((t ^ 2 + 4 * t + 2) - (t + 3) * (2 * t + 4)) / (t ^ 2 + 4 * t + 2) ^ 2 =
        1 / t - 4 / ((t ^ 2 + 4 * t + 2) ^ 2 * t) := fun t ht => by
    have hpos := hD t (mem_Ici.2 (mem_Ioi.1 ht).le)
    have ht0 : (0 : ℝ) < t := three_pos.trans ht
    field_simp
    ring
  have h := le_integral_Ioi_exp_neg_div (a := 3) three_pos
    (r := fun t => (t + 3) / (t ^ 2 + 4 * t + 2))
    (r' := fun t => ((t ^ 2 + 4 * t + 2) - (t + 3) * (2 * t + 4)) / (t ^ 2 + 4 * t + 2) ^ 2)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · norm_num at h
    linarith
  · have hN : HasDerivAt (fun t : ℝ => t + 3) 1 t := (hasDerivAt_id' t).add_const 3
    have hDd : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * t + 2) (2 * t + 4) t := by
      refine (((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul 4)).add_const
        2).congr_deriv ?_
      norm_num
    refine (hN.div hDd (hD t ht).ne').congr_deriv ?_
    ring
  · have hpos := hD t (mem_Ici.2 (mem_Ioi.1 ht).le)
    have ht0 : (0 : ℝ) < t := three_pos.trans ht
    rw [e t ht]
    have : 0 ≤ 4 / ((t ^ 2 + 4 * t + 2) ^ 2 * t) := by positivity
    linarith
  · have hpos := hD t (mem_Ici.2 (mem_Ioi.1 ht).le)
    have ht3 : (3 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := three_pos.trans ht
    rw [e t ht, sub_nonneg, div_le_div_iff₀ (by positivity) ht0]
    nlinarith [mul_pos hpos hpos, pow_pos ht0 2]
  · have ht0 : (0 : ℝ) < t := three_pos.trans ht
    positivity
  · have ht3 : (3 : ℝ) < t := ht
    rw [div_le_one (hD t (mem_Ici.2 ht3.le))]
    nlinarith [pow_pos (three_pos.trans ht3) 2]

/-! ### The tail integral and the constant -/

/-- The tail integral `H` of the weight. -/
noncomputable def weightTail (s : ℝ) : ℝ := ∫ t in Ioi s, weight (t - 1)

/-- The constant `α` of the linear sieve induction. Its value is `0.96068...`. -/
noncomputable def weightConst : ℝ := exp 2 * weightTail 2 / 2

theorem weightTail_eq (s : ℝ) : weightTail s = ∫ t in Ioi (s - 1), weight t := by
  have h := integral_Ioi_comp_add_right weight s (-1)
  simp only [← sub_eq_add_neg] at h
  exact h

theorem integrableOn_weight_sub (d c : ℝ) : IntegrableOn (fun t => weight (t - d)) (Ioi c) :=
  ((integrableOn_exp_neg_Ioi c).const_mul (exp d)).mono'
    (continuous_weight.comp (continuous_sub_right d)).aestronglyMeasurable
    (ae_of_all _ fun s => by
      rw [norm_eq_abs, abs_of_pos (weight_pos _)]
      refine (weight_le_exp_neg _).trans (le_of_eq ?_)
      rw [← exp_add]
      congr 1
      ring)

theorem weightTail_nonneg (s : ℝ) : 0 ≤ weightTail s :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (weight_pos _).le

theorem intervalIntegral_weight_of_le_two {a b : ℝ} (ha : a ≤ 2) (hb : b ≤ 2) :
    ∫ t in a..b, weight t = (b - a) * exp (-2) := by
  rw [intervalIntegral.integral_congr (g := fun _ => exp (-2)) fun t ht =>
    weight_of_le_two (ht.2.trans (max_le ha hb)), intervalIntegral.integral_const, smul_eq_mul]

/-- The tail integral at 2. -/
theorem weightTail_two :
    weightTail 2 = 2 * exp (-2) - exp (-3) + 3 * ∫ t in Ioi (3 : ℝ), exp (-t) / t := by
  have h12 := intervalIntegral_weight_of_le_two (a := 1) (b := 2) (by norm_num) le_rfl
  have h23 : ∫ t in (2 : ℝ)..3, weight t = exp (-2) - exp (-3) := by
    rw [intervalIntegral.integral_congr (g := fun t => exp (-t)) fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact weight_of_two_le_of_le_three ht.1 ht.2]
    simp
  have h3 : ∫ t in Ioi (3 : ℝ), weight t = 3 * ∫ t in Ioi (3 : ℝ), exp (-t) / t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [weight_of_three_le (mem_Ioi.1 ht).le, mul_div_assoc]
  have ha := intervalIntegral.integral_interval_add_Ioi (integrableOn_weight 1)
    (integrableOn_weight 2)
  have hb := intervalIntegral.integral_interval_add_Ioi (integrableOn_weight 2)
    (integrableOn_weight 3)
  rw [weightTail_eq, show (2 : ℝ) - 1 = 1 by norm_num]
  linarith

/-- The tail integral to the left of 3. -/
theorem weightTail_of_le_three {s : ℝ} (h3 : s ≤ 3) :
    weightTail s = weightTail 2 - (s - 2) * exp (-2) := by
  have h := intervalIntegral.integral_interval_add_Ioi (integrableOn_weight 1)
    (integrableOn_weight (s - 1))
  rw [intervalIntegral_weight_of_le_two (by norm_num) (by linarith)] at h
  rw [weightTail_eq, weightTail_eq, show (2 : ℝ) - 1 = 1 by norm_num]
  linarith

/-- The tail integral decays as `exp (-s)` from 3. -/
theorem weightTail_le_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    weightTail s ≤ exp (3 - s) * weightTail 3 := by
  have h := integral_Ioi_comp_add_right (fun t => weight (t - 1)) 3 (s - 3)
  have e : ∀ t : ℝ, t + (s - 3) - 1 = t - (4 - s) := fun t => by ring
  simp only [e, show 3 + (s - 3) = s by ring] at h
  rw [weightTail, weightTail, ← h, ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (integrableOn_weight_sub _ 3)
    ((integrableOn_weight_sub 1 3).const_mul _) measurableSet_Ioi fun t ht => ?_
  have h1 := weight_add_le (u := t - 1) (d := s - 3) (by linarith [mem_Ioi.1 ht]) (by linarith)
  rw [show t - (4 - s) = t - 1 + (s - 3) by ring, show 3 - s = -(s - 3) by ring]
  exact h1

theorem weightConst_eq :
    weightConst = 1 - exp (-1) / 2 + 3 / 2 * (exp 2 * ∫ t in Ioi (3 : ℝ), exp (-t) / t) := by
  have h1 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  have h2 : exp 2 * exp (-3) = exp (-1) := by rw [← exp_add]; norm_num
  rw [weightConst, weightTail_two]
  linear_combination h1 - h2 / 2

theorem weightTail_two_eq : weightTail 2 = 2 * weightConst * exp (-2) := by
  have h1 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  rw [weightConst]
  linear_combination (-weightTail 2) * h1

theorem exp_neg_one_gt : (0.36787944 : ℝ) < exp (-1) := by
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
  exact exp_one_lt_d9.trans (by norm_num)

theorem exp_neg_one_lt : exp (-1) < (0.36787945 : ℝ) := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
  exact lt_of_lt_of_le (by norm_num) exp_one_gt_d9.le

/-- The constant is at most `1 - 7 / 66 * exp (-1)`. -/
theorem weightConst_le : weightConst ≤ 1 - 7 / 66 * exp (-1) := by
  have h2 : exp 2 * exp (-3) = exp (-1) := by rw [← exp_add]; norm_num
  have h := mul_le_mul_of_nonneg_left integral_Ioi_three_exp_neg_div_le (exp_pos 2).le
  rw [weightConst_eq]
  linarith

/-- The constant is at least `1 - 5 / 46 * exp (-1)`. -/
theorem le_weightConst : 1 - 5 / 46 * exp (-1) ≤ weightConst := by
  have h2 : exp 2 * exp (-3) = exp (-1) := by rw [← exp_add]; norm_num
  have h := mul_le_mul_of_nonneg_left le_integral_Ioi_three_exp_neg_div (exp_pos 2).le
  rw [weightConst_eq]
  linarith

/-- The constant `α` is less than `0.961`. The value is `0.96068...`. -/
theorem weightConst_lt : weightConst < 961 / 1000 := by
  linarith [weightConst_le, exp_neg_one_gt]

/-- The constant `α` is more than `0.96`. -/
theorem weightConst_gt : 24 / 25 < weightConst := by
  linarith [le_weightConst, exp_neg_one_lt]

theorem weightConst_pos : 0 < weightConst := by linarith [weightConst_gt]

theorem weightConst_lt_one : weightConst < 1 := by linarith [weightConst_lt]

/-! ### The bounds on the tail integral -/

/-- The Padé bound for the exponential: `(2 - u) / (2 + u) ≤ exp (-u)` for `0 ≤ u`. -/
theorem two_sub_le_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) : 2 - u ≤ (2 + u) * exp (-u) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (2 + x) * exp (-x) + x - 2)
      (1 - (1 + x) * exp (-x)) x := fun x => by
    have h := ((((hasDerivAt_id x).const_add 2).mul ((hasDerivAt_neg x).exp)).add
      (hasDerivAt_id x)).sub_const 2
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hmono : MonotoneOn (fun x => (2 + x) * exp (-x) + x - 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun x _ => (hd x).continuousAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv, sub_nonneg]
    have h1 : (1 + x) * exp (-x) ≤ exp x * exp (-x) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) (exp_pos _).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at h1
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only [add_zero, neg_zero, exp_zero, mul_one] at h
  linarith

/-- The tail integral at 3. -/
theorem weightTail_three : weightTail 3 = (2 * weightConst - 1) * exp (-2) := by
  rw [weightTail_of_le_three le_rfl, weightTail_two_eq]
  ring

/-- The bound on the tail integral, with the constant `α`: `H s ≤ α * (s * h s)` for
`2 ≤ s`. -/
theorem weightTail_le {s : ℝ} (hs : 2 ≤ s) : weightTail s ≤ weightConst * (s * weight s) := by
  have hα0 := weightConst_pos
  have hα1 := weightConst_lt_one
  rcases le_total s 3 with h3 | h3
  · rw [weightTail_of_le_three h3, weightTail_two_eq, weight_of_two_le_of_le_three hs h3]
    have hu : 0 ≤ s - 2 := by linarith
    have hE : exp (-s) = exp (-2) * exp (-(s - 2)) := by
      rw [← exp_add]
      congr 1
      ring
    have h1 := two_sub_le_mul_exp_neg hu
    -- `(s * exp (-(s - 2)) ≤ 2`, because `s - 1 ≤ exp (s - 2)`.
    have h2 : s * exp (-(s - 2)) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s - 2)) (exp_pos (-(s - 2))).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h
      nlinarith [exp_pos (-(s - 2))]
    have h3 : 2 * weightConst - (s - 2) ≤ weightConst * (s * exp (-(s - 2))) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hα1.le) (sub_nonneg.2 h2)]
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (-2)).le]
  · refine (weightTail_le_of_three_le h3).trans ?_
    rw [weightTail_three, weight_of_three_le h3]
    have hE : exp (3 - s) * exp (-2) = exp 1 * exp (-s) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have he : exp 1 < 3 := exp_one_lt_three
    have h1 : (2 * weightConst - 1) * exp 1 ≤ 3 * weightConst := by
      nlinarith [exp_pos 1, exp_one_gt_two]
    have hs0 : s ≠ 0 := by linarith
    rw [show weightConst * (s * (3 * exp (-s) / s)) = 3 * weightConst * exp (-s) by
      field_simp]
    nlinarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-s)).le]

/-- The bound on the tail integral at 3, with the constant `α`: `H 3 ≤ α * (s * h s)` for
`1 ≤ s ≤ 3`. -/
theorem weightTail_three_le {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) :
    weightTail 3 ≤ weightConst * (s * weight s) := by
  have hα0 := weightConst_pos
  have hα1 := weightConst_lt_one
  rcases le_total s 2 with h2 | h2
  · rw [weightTail_three, weight_of_le_two h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    nlinarith
  · refine le_trans ?_ (weightTail_le h2)
    rw [weightTail_three, weightTail_of_le_three h3, weightTail_two_eq]
    nlinarith [exp_pos (-2)]

end LeanSieve.LinearSieve
