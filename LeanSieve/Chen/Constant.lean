/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Numerical
public import LeanSieve.LinearSieve.Functions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The constant of Chen's argument

Chen's weighted inequality is `R ≥ S - (1 / 2) * ∑ S_q - (1 / 2) * T - E`, with `z = N ^ (1 / 8)`
and `y = N ^ (1 / 3)`. See `LeanSieve.Chen.chen_weighted_inequality`. Let `X * V` be the main
term of the sieve for `S`, with `V` the product to `z`. Let `F` and `f` be the linear sieve
functions, and let `γ` be `Real.eulerMascheroniConstant`. The main terms are these multiples
of `X * V`:

* `f 4` for `S`. The level is `N ^ (1 / 2)`, so `s = 4`.
* `∫ u in 1/8..1/3, F (4 - 8 * u) / u` for `∑ S_q`. For `q = N ^ u` the level is
  `N ^ (1 / 2) / q`, so `s = 4 - 8 * u`.
* `exp γ / 2 * c` for `T`, with `c = ∫ β in 1/8..1/3, log (2 - 3 * β) / (β * (1 - β))`.
  The set of the switching step has about `c * N / log N` members. The upper bound sieve
  to `y` with level `N ^ (1 / 2)` has `s = 3 / 2`, and `F (3 / 2) * (3 / 8) = exp γ / 2`.
  The factor `3 / 8` is `log z / log y`. It changes the product to `y` into the product to `z`.

## Main results

* `integral_F_div`: `∫ u in 1/8..1/3, F (4 - 8 * u) / u = exp γ / 2 * log 6`.
* `f_four_sub_half_integral`: `f 4 - 1 / 2 * ∫ u in 1/8..1/3, F (4 - 8 * u) / u` is
  `exp γ / 4 * log (3 / 2)`.
* `chen_constant_eq`: `f 4 - 1 / 2 * ∫ u in 1/8..1/3, F (4 - 8 * u) / u - exp γ / 4 * c` is
  `exp γ / 4 * (log (3 / 2) - c)`. The factor `exp γ / 4` is half of `exp γ / 2`, because the
  weighted inequality has `(1 / 2) * T`.
* `chen_constant_ge`: the constant is at least `1 / 80`. Its value is `0.01887...`.

Each theorem takes the conditions on `F` and `f` that it needs as explicit hypotheses, with
the names of `LeanSieve.LinearSieve`.

The three multiples of `X * V` agree with Theorems 10.4, 10.5 and 10.6 of Nathanson's
*Additive Number Theory: The Classical Bases* as R. Baxter quotes them in the notes *Chen's
Theorem* (Columbia University, 2024): `exp γ * log 3 / 2`, `exp γ * log 6 / 2` and
`c * exp γ / 2`. The integral `c` is Lemma 52 of Bordignon, Johnston and Starichkova,
arXiv:2207.09452. This file proves the identities between the constants only. It does not
prove that the sums have these main terms.
-/

@[expose] public section

namespace LeanSieve.Chen

open Real Set intervalIntegral

variable {F f : ℝ → ℝ}

/-- The main term of `∑ S_q` in Chen's argument. -/
theorem integral_F_div
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s) :
    ∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u = exp eulerMascheroniConstant / 2 * log 6 := by
  set A := exp eulerMascheroniConstant
  have hle : (1 / 8 : ℝ) ≤ 1 / 3 := by norm_num
  have hcongr : ∀ u ∈ uIcc (1 / 8 : ℝ) (1 / 3),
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
  have hderiv : ∀ u ∈ uIcc (1 / 8 : ℝ) (1 / 3),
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
      MeasureTheory.volume (1 / 8) (1 / 3) := by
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
  have h6 : log (6 : ℝ) = log (3 / 4) - log (1 / 8) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h6]
  norm_num
  ring

/-- The main terms of `S - (1 / 2) * ∑ S_q` in Chen's argument. -/
theorem f_four_sub_half_integral (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    f 4 - 1 / 2 * ∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u =
      exp eulerMascheroniConstant / 4 * log (3 / 2) := by
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [LinearSieve.f_four hfc hF hf hf', integral_F_div hF, h6,
    log_div (by norm_num) (by norm_num)]
  ring

/-- The main terms of `S - (1 / 2) * ∑ S_q` leave a positive constant. -/
theorem f_four_sub_half_integral_pos (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    0 < f 4 - 1 / 2 * ∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u := by
  rw [f_four_sub_half_integral hfc hF hf hf']
  exact mul_pos (by positivity) (log_pos (by norm_num))

/-- The constant of the three main terms of Chen's argument, in closed form. -/
theorem chen_constant_eq (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    f 4 - 1 / 2 * (∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u) -
        exp eulerMascheroniConstant / 4 *
          ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β)) =
      exp eulerMascheroniConstant / 4 *
        (log (3 / 2) - ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β))) := by
  rw [f_four_sub_half_integral hfc hF hf hf']
  ring

/-- `exp γ` is greater than `3 / 2`. The value is `1.78107...`. -/
theorem three_halves_lt_exp_eulerMascheroniConstant :
    3 / 2 < exp eulerMascheroniConstant := by
  have h1 := add_one_le_exp (1 / 2 : ℝ)
  have h2 := exp_lt_exp.2 one_half_lt_eulerMascheroniConstant
  linarith

/-- The three main terms of Chen's argument leave a positive constant. The constant is the
multiple of `X * V` in the lower bound, where `X * V` is the main term of the sieve for `S`.
Its value is `0.01887...`. -/
theorem chen_constant_ge (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    1 / 80 ≤ f 4 - 1 / 2 * (∫ u in (1 / 8 : ℝ)..1 / 3, F (4 - 8 * u) / u) -
      exp eulerMascheroniConstant / 4 *
        ∫ β in (1 / 8 : ℝ)..1 / 3, log (2 - 3 * β) / (β * (1 - β)) := by
  rw [chen_constant_eq hfc hF hf hf']
  have h1 := three_halves_lt_exp_eulerMascheroniConstant
  have h2 := log_sub_integral_tripleDensity_gt
  nlinarith

end LeanSieve.Chen
