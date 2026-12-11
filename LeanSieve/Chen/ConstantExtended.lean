/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Constant
public import LeanSieve.Chen.NumericalExtended

/-!
# The constant of Chen's argument with `y = N ^ (3 / 10)`

The weighted inequality `LeanSieve.Chen.chen_weighted_inequality_three` is
`R ≥ S - (1 / 2) * ∑ S_q - (1 / 2) * T - T₃ - E`. Take `z = N ^ (1 / 8)` and
`y = N ^ (3 / 10)`. Let `X * V` be the main term of the sieve for `S`, with `V` the product to
`z`. Let `F` and `f` be the linear sieve functions, and let `γ` be
`Real.eulerMascheroniConstant`. The main terms are these multiples of `X * V`:

* `f 4` for `S`, as in `LeanSieve.Chen.chen_constant_eq`.
* `∫ u in 1/8..3/10, F (4 - 8 * u) / u` for `∑ S_q`. For `q = N ^ u` the level is
  `N ^ (1 / 2) / q`, so `s = 4 - 8 * u`. The argument `s` is in `[8 / 5, 3]`.
* `exp γ / 2 * J₁₂` for `T` and `exp γ / 2 * J₀₃` for `T₃`. The integrals `J₁₂` and `J₀₃`
  are in `LeanSieve.Chen.NumericalExtended`. The upper bound sieve to `N ^ w` with level
  `N ^ (1 / 2)` has `s = 1 / (2 * w)`, and `F (1 / (2 * w)) * ((1 / 8) / w) = exp γ / 2`
  for each `w` with `1 / 6 ≤ w`. So the factor is the factor of
  `LeanSieve.Chen.chen_constant_eq`.

## Main results

* `integral_F_div_three_tenths`: `∫ u in 1/8..3/10, F (4 - 8 * u) / u = exp γ / 2 * log (9 / 2)`.
* `f_four_sub_half_integral_three_tenths`:
  `f 4 - 1 / 2 * ∫ u in 1/8..3/10, F (4 - 8 * u) / u = exp γ / 4 * log 2`.
* `chen_constant_three_tenths_eq`: the constant
  `f 4 - 1 / 2 * ∫ u in 1/8..3/10, F (4 - 8 * u) / u - exp γ / 4 * (J₁₂ + 2 * J₀₃)` is
  `exp γ / 4 * (log 2 - (J₁₂ + 2 * J₀₃))`. The term `2 * J₀₃` has the factor 2 because the
  weighted inequality has `T₃` and `(1 / 2) * T`.
* `chen_constant_three_tenths_ge`: the constant is at least `1 / 25`. Its value is
  `0.04423...`. The value of the constant of `LeanSieve.Chen.chen_constant_ge` is `0.01887...`.

Each theorem takes the conditions on `F` and `f` that it needs as explicit hypotheses, with
the names of `LeanSieve.LinearSieve`.

This file proves the identities between the constants only. It does not prove that the sums
have these main terms. The proofs do not follow a source.
-/

@[expose] public section

namespace LeanSieve.Chen

open Real Set intervalIntegral

variable {F f : ℝ → ℝ}

/-- The main term of `∑ S_q` in Chen's argument with `y = N ^ (3 / 10)`. -/
theorem integral_F_div_three_tenths
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s) :
    ∫ u in (1 / 8 : ℝ)..3 / 10, F (4 - 8 * u) / u =
      exp eulerMascheroniConstant / 2 * log (9 / 2) := by
  set A := exp eulerMascheroniConstant
  have hle : (1 / 8 : ℝ) ≤ 3 / 10 := by norm_num
  have hcongr : ∀ u ∈ uIcc (1 / 8 : ℝ) (3 / 10),
      F (4 - 8 * u) / u = A / 2 * (u⁻¹ + 2 / (1 - 2 * u)) := fun u hu => by
    rw [uIcc_of_le hle] at hu
    have h1 := hu.1
    have h2 := hu.2
    have hu0 : u ≠ 0 := by linarith
    have hu1 : 1 - 2 * u ≠ 0 := by linarith
    have hu2 : 4 - 8 * u ≠ 0 := by linarith
    rw [hF (4 - 8 * u) (by linarith) (by linarith)]
    field_simp
    ring
  have hderiv : ∀ u ∈ uIcc (1 / 8 : ℝ) (3 / 10),
      HasDerivAt (fun u => A / 2 * (log u - log (1 - 2 * u)))
        (A / 2 * (u⁻¹ + 2 / (1 - 2 * u))) u := fun u hu => by
    rw [uIcc_of_le hle] at hu
    have h1 := hu.1
    have h2 := hu.2
    have hd : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 1
    have h := ((hasDerivAt_log (by linarith : u ≠ 0)).sub
      (hd.log (by linarith : 1 - 2 * u ≠ 0))).const_mul (A / 2)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun u : ℝ => A / 2 * (u⁻¹ + 2 / (1 - 2 * u)))
      MeasureTheory.volume (1 / 8) (3 / 10) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.add (continuousOn_inv₀.mono fun u hu => ?_)
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu => ?_))
    · have := hu.1
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
    · have := hu.2
      linarith
  rw [integral_congr hcongr, integral_eq_sub_of_hasDerivAt hderiv hint]
  have h92 : log (9 / 2 : ℝ) = log (3 / 4) - log (1 / 6) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have h34 : log (3 / 10 : ℝ) - log (1 - 2 * (3 / 10)) = log (3 / 4) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have h16 : log (1 / 8 : ℝ) - log (1 - 2 * (1 / 8)) = log (1 / 6) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h34, h16, h92]
  ring

/-- The main terms of `S - (1 / 2) * ∑ S_q` in Chen's argument with `y = N ^ (3 / 10)`. -/
theorem f_four_sub_half_integral_three_tenths (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    f 4 - 1 / 2 * ∫ u in (1 / 8 : ℝ)..3 / 10, F (4 - 8 * u) / u =
      exp eulerMascheroniConstant / 4 * log 2 := by
  have h9 : log (9 / 2 : ℝ) = 2 * log 3 - log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  rw [LinearSieve.f_four hfc hF hf hf', integral_F_div_three_tenths hF, h9]
  ring

/-- The constant of the main terms of Chen's argument with `y = N ^ (3 / 10)`, in closed
form. -/
theorem chen_constant_three_tenths_eq (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    f 4 - 1 / 2 * (∫ u in (1 / 8 : ℝ)..3 / 10, F (4 - 8 * u) / u) -
        exp eulerMascheroniConstant / 4 *
          ((∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))) +
            2 * ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t))) =
      exp eulerMascheroniConstant / 4 *
        (log 2 -
          ((∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))) +
            2 * ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t)))) := by
  rw [f_four_sub_half_integral_three_tenths hfc hF hf hf']
  ring

/-- `exp γ` is greater than `206 / 125`. The value is `1.78107...`. The bound is a bound for
`exp (1 / 2)`, which is `1.64872...`. -/
theorem lt_exp_eulerMascheroniConstant : 206 / 125 < exp eulerMascheroniConstant := by
  have h1 : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by
    rw [← exp_add]
    norm_num
  have h2 := exp_one_gt_d9
  have h3 := exp_pos (1 / 2 : ℝ)
  have h4 : (206 / 125 : ℝ) < exp (1 / 2) := by
    by_contra hcon
    have := mul_le_mul (not_lt.mp hcon) (not_lt.mp hcon) h3.le (by norm_num)
    norm_num at h2 this
    linarith
  exact h4.trans (exp_lt_exp.2 one_half_lt_eulerMascheroniConstant)

/-- The main terms of Chen's argument with `y = N ^ (3 / 10)` leave a positive constant. The
constant is the multiple of `X * V` in the lower bound, where `X * V` is the main term of the
sieve for `S`. Its value is `0.04423...`. -/
theorem chen_constant_three_tenths_ge (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    1 / 25 ≤ f 4 - 1 / 2 * (∫ u in (1 / 8 : ℝ)..3 / 10, F (4 - 8 * u) / u) -
      exp eulerMascheroniConstant / 4 *
        ((∫ t in (1 / 8 : ℝ)..3 / 10, log ((1 - t - 3 / 10) / (3 / 10)) / (t * (1 - t))) +
          2 * ∫ t in (3 / 10 : ℝ)..1 / 3, log ((1 - 2 * t) / t) / (t * (1 - t))) := by
  rw [chen_constant_three_tenths_eq hfc hF hf hf']
  have h1 := lt_exp_eulerMascheroniConstant
  have h2 := log_two_sub_integral_gt
  nlinarith

end LeanSieve.Chen
