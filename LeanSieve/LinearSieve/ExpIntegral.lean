/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The entire exponential integral and the Euler–Mascheroni constant

The entire exponential integral is `Ein z = ∫ u in 0..z, (1 - exp (-u)) / u`. This file proves
that `Ein z - log z` tends to `γ` as `z → ∞`. Here `γ` is `Real.eulerMascheroniConstant`.

## Main results

* `integrableOn_log_mul_exp_neg`: `log t * exp (-t)` is integrable on `(0, ∞)`.
* `integral_one_sub_exp_neg_div`: for `0 ≤ z`,
  `Ein z = (1 - exp (-z)) * log z - ∫ t in 0..z, log t * exp (-t)`.
* `tendsto_integral_one_sub_exp_neg_div_sub_log`: `Ein z - log z → γ` as `z → ∞`.

## Method

The function `(1 - exp (-t)) * log t` is continuous on `[0, z]` with the value 0 at 0. Its
derivative is `log t * exp (-t) + (1 - exp (-t)) / t`. The fundamental theorem of calculus
gives the identity. The limit follows from `Real.eulerMascheroniConstant_eq_neg_integral_log`
of Mathlib, which is `γ = -∫ t in Ioi 0, log t * exp (-t)`. The proofs do not follow a text.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- The function `log t * exp (-t)` is integrable on `(0, ∞)`. The integral of a function
that is not integrable is zero, and Mathlib proves that this integral is `-γ`. -/
theorem integrableOn_log_mul_exp_neg : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 0) := by
  by_contra h
  have h1 := eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h, neg_zero] at h1
  linarith [one_half_lt_eulerMascheroniConstant]

theorem one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - exp (-t) :=
  sub_nonneg.2 (exp_le_one_iff.2 (by linarith))

theorem one_sub_exp_neg_le (t : ℝ) : 1 - exp (-t) ≤ t := by
  linarith [add_one_le_exp (-t)]

/-- The integrand of the entire exponential integral is integrable on `[0, z]`. -/
theorem intervalIntegrable_one_sub_exp_neg_div {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun u : ℝ => (1 - exp (-u)) / u) volume 0 z := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_eq_abs, abs_of_nonneg (div_nonneg (one_sub_exp_neg_nonneg hu.1.le) hu.1.le),
    div_le_one hu.1]
  exact one_sub_exp_neg_le u

/-- The function `(1 - exp (-t)) * log t` is continuous on `[0, ∞)`. -/
theorem continuousOn_one_sub_exp_neg_mul_log :
    ContinuousOn (fun t : ℝ => (1 - exp (-t)) * log t) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | hpos
  · -- At 0 the function is between `-|t * log t|` and `|t * log t|`.
    have h0 : Tendsto (fun t : ℝ => |t * log t|) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := (continuous_mul_log.abs.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      simpa using h
    have key : Tendsto (fun t : ℝ => (1 - exp (-t)) * log t) (𝓝[Ici 0] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_mul, abs_of_nonneg (one_sub_exp_neg_nonneg ht),
        abs_of_nonneg (mem_Ici.1 ht)]
      exact mul_le_mul_of_nonneg_right (one_sub_exp_neg_le t) (abs_nonneg _)
    simpa [ContinuousWithinAt] using key
  · exact (((continuousAt_const.sub (continuous_exp.comp continuous_neg).continuousAt).mul
      (continuousAt_log hpos.ne'))).continuousWithinAt

/-- The entire exponential integral in terms of the integral of `log t * exp (-t)`. -/
theorem integral_one_sub_exp_neg_div {z : ℝ} (hz : 0 ≤ z) :
    ∫ u in (0 : ℝ)..z, (1 - exp (-u)) / u =
      (1 - exp (-z)) * log z - ∫ t in (0 : ℝ)..z, log t * exp (-t) := by
  have hlog : IntervalIntegrable (fun t : ℝ => log t * exp (-t)) volume 0 z :=
    intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  have hein := intervalIntegrable_one_sub_exp_neg_div hz
  have h := integral_eq_sub_of_hasDerivAt_of_le hz
    (f := fun t : ℝ => (1 - exp (-t)) * log t)
    (f' := fun t : ℝ => log t * exp (-t) + (1 - exp (-t)) / t)
    (continuousOn_one_sub_exp_neg_mul_log.mono Icc_subset_Ici_self) (fun t ht => ?_)
    (hlog.add hein)
  · rw [integral_add hlog hein] at h
    simp only [neg_zero, exp_zero, sub_self, zero_mul, sub_zero] at h
    linarith
  · have h1 : HasDerivAt (fun t : ℝ => 1 - exp (-t)) (exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    have h2 := h1.mul (hasDerivAt_log ht.1.ne')
    refine h2.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring

/-- The function `exp (-z) * log z` tends to 0 at infinity. -/
theorem tendsto_exp_neg_mul_log : Tendsto (fun z : ℝ => exp (-z) * log z) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with z hz
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), abs_of_nonneg (log_nonneg hz),
    pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    (exp_pos _).le

/-- The entire exponential integral minus the logarithm tends to the Euler–Mascheroni
constant. -/
theorem tendsto_integral_one_sub_exp_neg_div_sub_log :
    Tendsto (fun z : ℝ => (∫ u in (0 : ℝ)..z, (1 - exp (-u)) / u) - log z) atTop
      (𝓝 eulerMascheroniConstant) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_log_mul_exp_neg tendsto_id
  have h2 := (tendsto_exp_neg_mul_log.add h1).neg
  rw [zero_add, ← eulerMascheroniConstant_eq_neg_integral_log] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with z hz
  rw [integral_one_sub_exp_neg_div hz]
  simp only [id]
  ring

end LeanSieve.LinearSieve
