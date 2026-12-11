/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.ExpIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The adjoint function of the linear sieve

Let `E z = ∫ u in 0..z, (1 - exp (-u)) / u` and `w z = exp (-E z)`. The adjoint function is
`p s = ∫ z in Ioi 0, exp (-s * z) * w z` for `0 < s`. In this file `E` is `expIntegral`, `w`
is `adjointWeight` and `p` is `sieveAdjoint`.

## Main results

* `hasDerivAt_sieveAdjoint`: `p' s = -p (s + 1) / s` for `0 < s`.
* `hasDerivAt_mul_sieveAdjoint`: `(s * p s)' = p s - p (s + 1)` for `0 < s`.
* `sieveAdjoint_one`: `p 1 = exp (-γ)`, with `γ` the Euler–Mascheroni constant.
* `sieveAdjoint_le`, `le_sieveAdjoint`: `1 / s - 4 / s ^ 2 ≤ p s ≤ 1 / s` for `0 < s`.
* `tendsto_mul_sieveAdjoint`: `s * p s → 1` as `s → ∞`.

## Method

The weight satisfies `(z * w z)' = exp (-z) * w z`. Integration by parts with this identity
gives `p (s + 1) = s * ∫ z in Ioi 0, z * exp (-s * z) * w z`, and the integral is `-p' s`.
The same identity gives `p 1 = lim z * w z`, and the limit is `exp (-γ)` by
`tendsto_integral_one_sub_exp_neg_div_sub_log`. The bounds follow from `1 - z ≤ w z ≤ 1`.

The proofs were written for the plan of this project. No text was read for them.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology MeasureTheory intervalIntegral

/-! ### The entire exponential integral -/

/-- The entire exponential integral `E z = ∫ u in 0..z, (1 - exp (-u)) / u`. -/
noncomputable def expIntegral (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, (1 - exp (-u)) / u

theorem expIntegral_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ expIntegral z :=
  integral_nonneg hz fun _ hu => div_nonneg (one_sub_exp_neg_nonneg hu.1) hu.1

theorem expIntegral_le {z : ℝ} (hz : 0 ≤ z) : expIntegral z ≤ z := by
  have h : ∫ u in (0 : ℝ)..z, (1 - exp (-u)) / u ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) :=
    integral_mono_on hz (intervalIntegrable_one_sub_exp_neg_div hz) intervalIntegrable_const
      fun u hu => by
        rcases hu.1.eq_or_lt with rfl | h0
        · simp
        · exact (div_le_one h0).2 (one_sub_exp_neg_le u)
  simpa [expIntegral] using h

theorem hasDerivAt_expIntegral {z : ℝ} (hz : 0 < z) :
    HasDerivAt expIntegral ((1 - exp (-z)) / z) z := by
  have hc : ContinuousOn (fun u : ℝ => (1 - exp (-u)) / u) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => (mem_Ioi.1 hu).ne'
  exact integral_hasDerivAt_right (intervalIntegrable_one_sub_exp_neg_div hz.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hc.continuousAt (Ioi_mem_nhds hz))

/-! ### The weight -/

/-- The weight `w z = exp (-E z)` of the adjoint function. -/
noncomputable def adjointWeight (z : ℝ) : ℝ := exp (-expIntegral z)

theorem adjointWeight_pos (z : ℝ) : 0 < adjointWeight z := exp_pos _

theorem adjointWeight_le_one {z : ℝ} (hz : 0 ≤ z) : adjointWeight z ≤ 1 :=
  exp_le_one_iff.2 (by linarith [expIntegral_nonneg hz])

theorem one_sub_le_adjointWeight {z : ℝ} (hz : 0 ≤ z) : 1 - z ≤ adjointWeight z := by
  have h := add_one_le_exp (-expIntegral z)
  rw [adjointWeight]
  linarith [expIntegral_le hz]

theorem hasDerivAt_adjointWeight {z : ℝ} (hz : 0 < z) :
    HasDerivAt adjointWeight (-((1 - exp (-z)) / z) * adjointWeight z) z := by
  have h : HasDerivAt (fun u => exp (-expIntegral u))
      (exp (-expIntegral z) * -((1 - exp (-z)) / z)) z := (hasDerivAt_expIntegral hz).neg.exp
  exact h.congr_deriv (by rw [adjointWeight]; ring)

/-- The identity `(z * w z)' = exp (-z) * w z`. -/
theorem hasDerivAt_mul_adjointWeight {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u => u * adjointWeight u) (exp (-z) * adjointWeight z) z := by
  refine ((hasDerivAt_id' z).mul (hasDerivAt_adjointWeight hz)).congr_deriv ?_
  field_simp
  ring

theorem continuousOn_adjointWeight : ContinuousOn adjointWeight (Ioi 0) := fun _ hz =>
  (hasDerivAt_adjointWeight hz).continuousAt.continuousWithinAt

/-- The function `z * w z` tends to `exp (-γ)` at infinity. -/
theorem tendsto_mul_adjointWeight :
    Tendsto (fun z => z * adjointWeight z) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto _).comp tendsto_integral_one_sub_exp_neg_div_sub_log.neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  simp only [Function.comp_apply]
  rw [neg_sub, exp_sub, exp_log hz, adjointWeight, expIntegral, exp_neg, div_eq_mul_inv]

/-! ### Integrability -/

theorem mul_exp_neg_mul_le {a : ℝ} (ha : 0 < a) (z : ℝ) :
    z * exp (-a * z) ≤ 2 / a * exp (-(a / 2) * z) := by
  have h2 : z ≤ 2 / a * exp (a / 2 * z) :=
    calc z = 2 / a * (a / 2 * z) := by field_simp
      _ ≤ 2 / a * exp (a / 2 * z) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (a / 2 * z)]) (by positivity)
  have h3 : exp (-(a / 2) * z) = exp (a / 2 * z) * exp (-a * z) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le

theorem aestronglyMeasurable_adjoint_integrand (g : ℝ → ℝ) (hg : Continuous g) :
    AEStronglyMeasurable (fun z => g z * adjointWeight z) (volume.restrict (Ioi 0)) :=
  (hg.continuousOn.mul continuousOn_adjointWeight).aestronglyMeasurable measurableSet_Ioi

theorem integrableOn_exp_mul_adjointWeight {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun z => exp (-s * z) * adjointWeight z) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hs).mono'
    (aestronglyMeasurable_adjoint_integrand _ (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (adjointWeight_pos z))]
  exact mul_le_of_le_one_right (exp_pos _).le (adjointWeight_le_one (mem_Ioi.1 hz).le)

theorem integrableOn_mul_exp_mul_adjointWeight {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun z => z * exp (-s * z) * adjointWeight z) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hs)).const_mul (2 / s)).mono'
    (aestronglyMeasurable_adjoint_integrand _ (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz0 : 0 < z := hz
  rw [norm_eq_abs, abs_of_pos (mul_pos (mul_pos hz0 (exp_pos _)) (adjointWeight_pos z))]
  exact (mul_le_of_le_one_right (mul_pos hz0 (exp_pos _)).le (adjointWeight_le_one hz0.le)).trans
    (mul_exp_neg_mul_le hs z)

/-! ### The adjoint function -/

/-- The adjoint function `p s = ∫ z in Ioi 0, exp (-s * z) * w z` of the linear sieve. -/
noncomputable def sieveAdjoint (s : ℝ) : ℝ := ∫ z in Ioi 0, exp (-s * z) * adjointWeight z

theorem sieveAdjoint_nonneg (s : ℝ) : 0 ≤ sieveAdjoint s :=
  integral_nonneg fun z => (mul_pos (exp_pos _) (adjointWeight_pos z)).le

theorem integral_Ioi_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ z in Ioi (0 : ℝ), exp (-s * z) = 1 / s := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hs) 0]
  simp

/-- The upper bound `p s ≤ 1 / s`. -/
theorem sieveAdjoint_le {s : ℝ} (hs : 0 < s) : sieveAdjoint s ≤ 1 / s := by
  rw [← integral_Ioi_exp_neg_mul hs]
  exact setIntegral_mono_on (integrableOn_exp_mul_adjointWeight hs)
    (exp_neg_integrableOn_Ioi 0 hs) measurableSet_Ioi fun z hz =>
      mul_le_of_le_one_right (exp_pos _).le (adjointWeight_le_one (mem_Ioi.1 hz).le)

/-- The lower bound `1 / s - 4 / s ^ 2 ≤ p s`. -/
theorem le_sieveAdjoint {s : ℝ} (hs : 0 < s) : 1 / s - 4 / s ^ 2 ≤ sieveAdjoint s := by
  have h1 := exp_neg_integrableOn_Ioi 0 hs
  have h2 := (exp_neg_integrableOn_Ioi 0 (half_pos hs)).const_mul (2 / s)
  have e : ∫ z in Ioi (0 : ℝ), (exp (-s * z) - 2 / s * exp (-(s / 2) * z)) =
      1 / s - 4 / s ^ 2 := by
    rw [integral_sub h1 h2, integral_Ioi_exp_neg_mul hs, MeasureTheory.integral_const_mul,
      integral_Ioi_exp_neg_mul (half_pos hs)]
    field_simp
    ring
  rw [← e]
  refine setIntegral_mono_on (h1.sub h2) (integrableOn_exp_mul_adjointWeight hs)
    measurableSet_Ioi fun z hz => ?_
  have hz0 : 0 ≤ z := (mem_Ioi.1 hz).le
  have h3 := mul_le_mul_of_nonneg_left (one_sub_le_adjointWeight hz0) (exp_pos (-s * z)).le
  linarith [mul_exp_neg_mul_le hs z]

/-- The function `s * p s` tends to 1 at infinity. -/
theorem tendsto_mul_sieveAdjoint : Tendsto (fun s => s * sieveAdjoint s) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 1 - 4 / s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have h1 := mul_le_mul_of_nonneg_left (le_sieveAdjoint hs) hs.le
    have e : s * (1 / s - 4 / s ^ 2) = 1 - 4 / s := by
      field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have h1 := mul_le_mul_of_nonneg_left (sieveAdjoint_le hs) hs.le
    rwa [mul_one_div_cancel hs.ne'] at h1

/-- The derivative of the adjoint function as an integral. -/
theorem hasDerivAt_sieveAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt sieveAdjoint (-∫ z in Ioi 0, z * exp (-s * z) * adjointWeight z) s := by
  have hb := (exp_neg_integrableOn_Ioi 0 (half_pos (half_pos hs))).const_mul (2 / (s / 2))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := fun x z => exp (-x * z) * adjointWeight z)
    (F' := fun x z => exp (-x * z) * -z * adjointWeight z) (x₀ := s)
    (bound := fun z => 2 / (s / 2) * exp (-(s / 2 / 2) * z))
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun x => aestronglyMeasurable_adjoint_integrand _ (by fun_prop))
    (integrableOn_exp_mul_adjointWeight hs)
    (aestronglyMeasurable_adjoint_integrand _ (by fun_prop)) ?_ hb ?_
  · refine key.2.congr_deriv ?_
    rw [← MeasureTheory.integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz x hx
    have hz0 : 0 < z := hz
    have hx2 : s / 2 < x := hx
    rw [norm_mul, norm_mul, norm_neg, norm_eq_abs, norm_eq_abs, norm_eq_abs,
      abs_of_pos (exp_pos _), abs_of_pos hz0, abs_of_pos (adjointWeight_pos z)]
    have h1 : exp (-x * z) ≤ exp (-(s / 2) * z) := exp_le_exp.2 (by nlinarith)
    calc exp (-x * z) * z * adjointWeight z ≤ exp (-(s / 2) * z) * z * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hz0.le) (adjointWeight_le_one hz0.le)
            (adjointWeight_pos z).le (mul_pos (exp_pos _) hz0).le
      _ = z * exp (-(s / 2) * z) := by ring
      _ ≤ _ := mul_exp_neg_mul_le (half_pos hs) z
  · refine Eventually.of_forall fun z x _ => ?_
    have h := ((hasDerivAt_id x).neg.mul_const z).exp.mul_const (adjointWeight z)
    simpa using h

/-- Integration by parts: `p (s + 1) = s * ∫ z in Ioi 0, z * exp (-s * z) * w z`. -/
theorem sieveAdjoint_add_one {s : ℝ} (hs : 0 < s) :
    sieveAdjoint (s + 1) = s * ∫ z in Ioi 0, z * exp (-s * z) * adjointWeight z := by
  have hi1 := integrableOn_exp_mul_adjointWeight (add_pos hs one_pos)
  have hi2 := (integrableOn_mul_exp_mul_adjointWeight hs).const_mul s
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun z => exp (-s * z) * (z * adjointWeight z))
    (f' := fun z => exp (-(s + 1) * z) * adjointWeight z -
      s * (z * exp (-s * z) * adjointWeight z)) ?_ (fun z hz => ?_) (hi1.sub hi2) ?_
  · rw [integral_sub hi1 hi2, MeasureTheory.integral_const_mul] at h
    simp only [zero_mul, mul_zero, sub_zero] at h
    rw [sieveAdjoint]
    linarith
  · -- At 0 the function is at most `z` in absolute value.
    have key : Tendsto (fun z => exp (-s * z) * (z * adjointWeight z)) (𝓝[Ici 0] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : 0 ≤ z := hz
      rw [norm_eq_abs, abs_of_nonneg (by have := adjointWeight_pos z; positivity)]
      calc exp (-s * z) * (z * adjointWeight z) ≤ 1 * (z * 1) :=
            mul_le_mul (exp_le_one_iff.2 (by nlinarith))
              (mul_le_mul_of_nonneg_left (adjointWeight_le_one hz0) hz0)
              (mul_nonneg hz0 (adjointWeight_pos z).le) zero_le_one
        _ = id z := by simp
    simpa [ContinuousWithinAt] using key
  · have hz0 : 0 < z := hz
    have h1 := ((hasDerivAt_id z).const_mul (-s)).exp.mul (hasDerivAt_mul_adjointWeight hz0)
    refine h1.congr_deriv ?_
    have e : exp (-(s + 1) * z) = exp (-s * z) * exp (-z) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [id]
    rw [e]
    ring
  · have h1 : Tendsto (fun z : ℝ => exp (-s * z)) atTop (𝓝 0) := by
      have := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
      simpa [Function.comp_def] using this
    simpa using h1.mul tendsto_mul_adjointWeight

/-- The adjoint equation: `s * p' s = -p (s + 1)` for `0 < s`. -/
theorem hasDerivAt_sieveAdjoint {s : ℝ} (hs : 0 < s) :
    HasDerivAt sieveAdjoint (-sieveAdjoint (s + 1) / s) s := by
  refine (hasDerivAt_sieveAdjoint_integral hs).congr_deriv ?_
  rw [sieveAdjoint_add_one hs, neg_div, mul_div_cancel_left₀ _ hs.ne']

/-- The adjoint equation in the form `(s * p s)' = p s - p (s + 1)`. -/
theorem hasDerivAt_mul_sieveAdjoint {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => u * sieveAdjoint u) (sieveAdjoint s - sieveAdjoint (s + 1)) s := by
  refine ((hasDerivAt_id' s).mul (hasDerivAt_sieveAdjoint hs)).congr_deriv ?_
  field_simp
  ring

theorem continuousOn_sieveAdjoint : ContinuousOn sieveAdjoint (Ioi 0) := fun _ hs =>
  (hasDerivAt_sieveAdjoint hs).continuousAt.continuousWithinAt

/-- The value `p 1 = exp (-γ)`. This is where the Euler–Mascheroni constant enters the linear
sieve. -/
theorem sieveAdjoint_one : sieveAdjoint 1 = exp (-eulerMascheroniConstant) := by
  have hi : IntegrableOn (fun z => exp (-z) * adjointWeight z) (Ioi 0) := by
    simpa using integrableOn_exp_mul_adjointWeight one_pos
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f := fun z => z * adjointWeight z) ?_ (fun z hz => hasDerivAt_mul_adjointWeight hz) hi
    tendsto_mul_adjointWeight
  · simpa [sieveAdjoint] using h
  · have key : Tendsto (fun z => z * adjointWeight z) (𝓝[Ici 0] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : 0 ≤ z := hz
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hz0 (adjointWeight_pos z).le)]
      exact mul_le_of_le_one_right hz0 (adjointWeight_le_one hz0)
    simpa [ContinuousWithinAt] using key

end LeanSieve.LinearSieve
