/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.Iterates
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The series of the functions `f_n`

The series are `seriesUpper s = 1 + ∑ f_n s` over odd `n` and `seriesLower s = 1 - ∑ f_n s`
over even `n ≥ 2`. Here `f_n` is `sieveIter n`. The sums without the 1 are `oddSum` and
`evenSum`.

## Main results

* `summable_sieveIter_odd`, `summable_sieveIter_even`: the series converge, for `1 ≤ s` and
  for `2 ≤ s`.
* `oddSum_le`, `evenSum_le`: `seriesUpper s - 1 ≤ 2 * exp 2 / (1 - α ^ 2) * h s` for `1 ≤ s`
  and `1 - seriesLower s ≤ 2 * exp 2 * α / (1 - α ^ 2) * h s` for `2 ≤ s`. Here `h` is
  `weight` and `α` is `weightConst`.
* `continuousOn_seriesUpper`, `continuousOn_seriesLower`: the series are continuous on
  `[1, ∞)` and on `[2, ∞)`.
* `hasDerivAt_mul_seriesUpper`: `(s * seriesUpper s)' = seriesLower (s - 1)` for `3 < s`.
* `hasDerivAt_mul_seriesLower`: `(s * seriesLower s)' = seriesUpper (s - 1)` for `2 < s`.
* `mul_seriesUpper_of_le_three`: `s * seriesUpper s = 3 * seriesUpper 3` for `1 ≤ s ≤ 3`.

This file does not prove that `seriesUpper` and `seriesLower` are the linear sieve functions.
That needs `seriesLower 2 = 0` and `3 * seriesUpper 3 = 2 * exp γ`.

## Method

The two series are the two displays that start Section 2.1 of M. Bordignon, D. R. Johnston
and V. Starichkova, *An explicit version of Chen's theorem and the linear sieve*,
arXiv:2207.09452. The second display of that text has the sum over odd `n`. The proof of the
proposition on `G (z, λ±)` in Section 2.4 of the text uses the even `n`, and this file uses
the even `n`. The text quotes Theorem 9.4 of M. B. Nathanson, *Additive Number Theory: The
Classical Bases* for the displays and gives no proof. This project did not read that book.

The proofs here use the bound `sieveIter_le`, so each series has a geometric majorant. The
integral equation of `f_n` gives `s * oddSum s = ∑ ∫ t in Ioi s, f_n (t - 1)` over even `n`
for `3 ≤ s`. The sum and the integral change places, and the sum of the integrands is
continuous. The fundamental theorem of calculus gives the derivative.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology MeasureTheory

/-! ### A series of tail integrals -/

/-- The derivative of a series of tail integrals. Each integrand has a bound
`u k * weight (t - 1)` with a summable `u`. -/
theorem hasDerivAt_tsum_integral_Ioi {φ : ℕ → ℝ → ℝ} {c : ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hu0 : ∀ k, 0 ≤ u k) (hc : ∀ k, ContinuousOn (φ k) (Ioi c))
    (h0 : ∀ k, ∀ t ∈ Ioi c, 0 ≤ φ k t) (hle : ∀ k, ∀ t ∈ Ioi c, φ k t ≤ u k * weight (t - 1))
    {s : ℝ} (hs : c < s) :
    HasDerivAt (fun x => ∑' k, ∫ t in Ioi x, φ k t) (-∑' k, φ k s) s := by
  have hint : ∀ k, IntegrableOn (φ k) (Ioi c) := fun k =>
    Integrable.mono' ((integrableOn_weight_sub 1 c).const_mul (u k))
      ((hc k).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [norm_eq_abs, abs_of_nonneg (h0 k t ht)]
        exact hle k t ht)
  have hsum : ∀ t ∈ Ioi c, Summable fun k => φ k t := fun t ht =>
    Summable.of_nonneg_of_le (fun k => h0 k t ht) (fun k => hle k t ht) (hu.mul_right _)
  have hGc : ContinuousOn (fun t => ∑' k, φ k t) (Ioi c) :=
    continuousOn_tsum hc hu fun k t ht => by
      rw [norm_eq_abs, abs_of_nonneg (h0 k t ht)]
      exact (hle k t ht).trans (mul_le_of_le_one_right (hu0 k) (weight_le_one _))
  have hG0 : ∀ t ∈ Ioi c, 0 ≤ ∑' k, φ k t := fun t ht => tsum_nonneg fun k => h0 k t ht
  have hGle : ∀ t ∈ Ioi c, ∑' k, φ k t ≤ (∑' k, u k) * weight (t - 1) := fun t ht => by
    rw [← tsum_mul_right]
    exact (hsum t ht).tsum_le_tsum (fun k => hle k t ht) (hu.mul_right _)
  have hGi : IntegrableOn (fun t => ∑' k, φ k t) (Ioi c) :=
    Integrable.mono' ((integrableOn_weight_sub 1 c).const_mul (∑' k, u k))
      (hGc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [norm_eq_abs, abs_of_nonneg (hG0 t ht)]
        exact hGle t ht)
  have key : ∀ x, c ≤ x → ∑' k, ∫ t in Ioi x, φ k t = ∫ t in Ioi x, ∑' k, φ k t := by
    intro x hx
    have hix : ∀ k, IntegrableOn (φ k) (Ioi x) := fun k =>
      (hint k).mono_set (Ioi_subset_Ioi hx)
    refine integral_tsum_of_summable_integral_norm hix ?_
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
      (fun k => ?_) (hu.mul_right (weightTail x))
    rw [weightTail, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hix k).norm ((integrableOn_weight_sub 1 x).const_mul _)
      measurableSet_Ioi fun t ht => ?_
    rw [norm_eq_abs, abs_of_nonneg (h0 k t (hx.trans_lt ht))]
    exact hle k t (hx.trans_lt ht)
  refine (hasDerivAt_integral_Ioi hGi hGc hs).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact key x (mem_Ioi.1 hx).le

/-! ### The majorants -/

theorem weightConst_sq_lt_one : weightConst ^ 2 < 1 := by
  nlinarith [weightConst_pos, weightConst_lt_one]

theorem hasSum_bound_odd : HasSum (fun k : ℕ => 2 * exp 2 * weightConst ^ (2 * k))
    (2 * exp 2 / (1 - weightConst ^ 2)) := by
  have h := (hasSum_geometric_of_lt_one (sq_nonneg weightConst) weightConst_sq_lt_one).mul_left
    (2 * exp 2)
  simpa only [pow_mul, div_eq_mul_inv] using h

theorem hasSum_bound_even : HasSum (fun k : ℕ => 2 * exp 2 * weightConst ^ (2 * k + 1))
    (2 * exp 2 * weightConst / (1 - weightConst ^ 2)) := by
  have h := hasSum_bound_odd.mul_right weightConst
  have e : (fun k : ℕ => 2 * exp 2 * weightConst ^ (2 * k) * weightConst) =
      fun k : ℕ => 2 * exp 2 * weightConst ^ (2 * k + 1) := funext fun k => by ring
  rw [e] at h
  convert h using 1
  ring

theorem iterDom_odd (k : ℕ) : iterDom (2 * k + 1) = 1 := by simp [iterDom]

theorem iterDom_even (k : ℕ) : iterDom (2 * k + 2) = 2 := by simp [iterDom, Nat.even_add]

theorem iterCut_odd (k : ℕ) : iterCut (2 * k + 3) = 3 := by
  simp [iterCut, Nat.even_add, Nat.not_even_iff_odd.2 (by decide : Odd 3)]

theorem iterCut_even (k : ℕ) : iterCut (2 * k + 2) = 2 := by simp [iterCut, Nat.even_add]

theorem sieveIter_odd_le (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    sieveIter (2 * k + 1) s ≤ 2 * exp 2 * weightConst ^ (2 * k) * weight s :=
  (sieveIter_succ_props (2 * k)).2.2.2 s (by rwa [iterDom_odd])

theorem sieveIter_even_le (k : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    sieveIter (2 * k + 2) s ≤ 2 * exp 2 * weightConst ^ (2 * k + 1) * weight s :=
  (sieveIter_succ_props (2 * k + 1)).2.2.2 s (by rwa [iterDom_even])

theorem bound_odd_nonneg (k : ℕ) : 0 ≤ 2 * exp 2 * weightConst ^ (2 * k) := by
  have := weightConst_pos
  positivity

theorem bound_even_nonneg (k : ℕ) : 0 ≤ 2 * exp 2 * weightConst ^ (2 * k + 1) := by
  have := weightConst_pos
  positivity

/-! ### The series -/

/-- The sum of `f_n` over the odd `n`. -/
noncomputable def oddSum (s : ℝ) : ℝ := ∑' k : ℕ, sieveIter (2 * k + 1) s

/-- The sum of `f_n` over the even `n ≥ 2`. -/
noncomputable def evenSum (s : ℝ) : ℝ := ∑' k : ℕ, sieveIter (2 * k + 2) s

/-- The series for the upper function of the linear sieve. -/
noncomputable def seriesUpper (s : ℝ) : ℝ := 1 + oddSum s

/-- The series for the lower function of the linear sieve. -/
noncomputable def seriesLower (s : ℝ) : ℝ := 1 - evenSum s

/-- The series over the odd `n` converges for `1 ≤ s`. -/
theorem summable_sieveIter_odd {s : ℝ} (hs : 1 ≤ s) :
    Summable fun k : ℕ => sieveIter (2 * k + 1) s :=
  Summable.of_nonneg_of_le (fun _ => sieveIter_nonneg (by lia) (by linarith))
    (fun k => sieveIter_odd_le k hs) (hasSum_bound_odd.summable.mul_right _)

/-- The series over the even `n` converges for `2 ≤ s`. -/
theorem summable_sieveIter_even {s : ℝ} (hs : 2 ≤ s) :
    Summable fun k : ℕ => sieveIter (2 * k + 2) s :=
  Summable.of_nonneg_of_le (fun _ => sieveIter_nonneg (by lia) (by linarith))
    (fun k => sieveIter_even_le k hs) (hasSum_bound_even.summable.mul_right _)

theorem oddSum_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ oddSum s :=
  tsum_nonneg fun _ => sieveIter_nonneg (by lia) hs

theorem evenSum_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ evenSum s :=
  tsum_nonneg fun _ => sieveIter_nonneg (by lia) hs

/-- The bound for `seriesUpper s - 1`. -/
theorem oddSum_le {s : ℝ} (hs : 1 ≤ s) :
    oddSum s ≤ 2 * exp 2 / (1 - weightConst ^ 2) * weight s := by
  rw [← hasSum_bound_odd.tsum_eq, ← tsum_mul_right]
  exact (summable_sieveIter_odd hs).tsum_le_tsum (fun k => sieveIter_odd_le k hs)
    (hasSum_bound_odd.summable.mul_right _)

/-- The bound for `1 - seriesLower s`. -/
theorem evenSum_le {s : ℝ} (hs : 2 ≤ s) :
    evenSum s ≤ 2 * exp 2 * weightConst / (1 - weightConst ^ 2) * weight s := by
  rw [← hasSum_bound_even.tsum_eq, ← tsum_mul_right]
  exact (summable_sieveIter_even hs).tsum_le_tsum (fun k => sieveIter_even_le k hs)
    (hasSum_bound_even.summable.mul_right _)

theorem continuousOn_oddSum : ContinuousOn oddSum (Ici 1) :=
  continuousOn_tsum
    (fun k => (continuousOn_sieveIter (n := 2 * k + 1) (by lia)).mono fun s hs =>
      mem_Ioi.2 (lt_of_lt_of_le one_pos hs))
    hasSum_bound_odd.summable fun k s hs => by
      have hs1 : (1 : ℝ) ≤ s := hs
      rw [norm_eq_abs, abs_of_nonneg (sieveIter_nonneg (by lia) (by linarith))]
      exact (sieveIter_odd_le k hs1).trans
        (mul_le_of_le_one_right (bound_odd_nonneg k) (weight_le_one s))

theorem continuousOn_evenSum : ContinuousOn evenSum (Ici 2) :=
  continuousOn_tsum
    (fun k => (continuousOn_sieveIter (n := 2 * k + 2) (by lia)).mono fun s hs =>
      mem_Ioi.2 (lt_of_lt_of_le two_pos hs))
    hasSum_bound_even.summable fun k s hs => by
      have hs2 : (2 : ℝ) ≤ s := hs
      rw [norm_eq_abs, abs_of_nonneg (sieveIter_nonneg (by lia) (by linarith))]
      exact (sieveIter_even_le k hs2).trans
        (mul_le_of_le_one_right (bound_even_nonneg k) (weight_le_one s))

/-- The upper series is continuous on `[1, ∞)`. -/
theorem continuousOn_seriesUpper : ContinuousOn seriesUpper (Ici 1) :=
  continuousOn_const.add continuousOn_oddSum

/-- The lower series is continuous on `[2, ∞)`. -/
theorem continuousOn_seriesLower : ContinuousOn seriesLower (Ici 2) :=
  continuousOn_const.sub continuousOn_evenSum

/-! ### The delay equations -/

theorem mul_oddSum {s : ℝ} (hs : 3 ≤ s) :
    s * oddSum s = ∑' k : ℕ, ∫ t in Ioi s, sieveIter (2 * k + 2) (t - 1) := by
  have hsum := (summable_sieveIter_odd (by linarith : (1 : ℝ) ≤ s)).mul_left s
  rw [oddSum, ← tsum_mul_left, hsum.tsum_eq_zero_add, mul_zero, zero_add,
    sieveIter_one_of_three_le hs, mul_zero, zero_add]
  refine tsum_congr fun k => ?_
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
  exact mul_sieveIter (2 * k + 1) (by rw [iterCut_odd k]; exact hs)

theorem mul_evenSum {s : ℝ} (hs : 2 ≤ s) :
    s * evenSum s = ∑' k : ℕ, ∫ t in Ioi s, sieveIter (2 * k + 1) (t - 1) := by
  rw [evenSum, ← tsum_mul_left]
  exact tsum_congr fun k => mul_sieveIter (2 * k) (by rw [iterCut_even]; exact hs)

theorem hasDerivAt_mul_oddSum {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x * oddSum x) (-evenSum (s - 1)) s := by
  have h := hasDerivAt_tsum_integral_Ioi (φ := fun k t => sieveIter (2 * k + 2) (t - 1))
    (c := 3) hasSum_bound_even.summable bound_even_nonneg
    (fun k => (continuousOn_sieveIter (by lia)).comp (continuous_sub_right 1).continuousOn
      fun t ht => mem_Ioi.2 (by linarith [mem_Ioi.1 ht]))
    (fun k t ht => sieveIter_nonneg (by lia) (by linarith [mem_Ioi.1 ht]))
    (fun k t ht => sieveIter_even_le k (by linarith [mem_Ioi.1 ht])) hs
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact mul_oddSum (mem_Ioi.1 hx).le

theorem hasDerivAt_mul_evenSum {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * evenSum x) (-oddSum (s - 1)) s := by
  have h := hasDerivAt_tsum_integral_Ioi (φ := fun k t => sieveIter (2 * k + 1) (t - 1))
    (c := 2) hasSum_bound_odd.summable bound_odd_nonneg
    (fun k => (continuousOn_sieveIter (by lia)).comp (continuous_sub_right 1).continuousOn
      fun t ht => mem_Ioi.2 (by linarith [mem_Ioi.1 ht]))
    (fun k t ht => sieveIter_nonneg (by lia) (by linarith [mem_Ioi.1 ht]))
    (fun k t ht => sieveIter_odd_le k (by linarith [mem_Ioi.1 ht])) hs
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact mul_evenSum (mem_Ioi.1 hx).le

/-- The delay equation of the upper series: `(s * seriesUpper s)' = seriesLower (s - 1)` for
`3 < s`. -/
theorem hasDerivAt_mul_seriesUpper {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x * seriesUpper x) (seriesLower (s - 1)) s := by
  have h := (hasDerivAt_id' s).add (hasDerivAt_mul_oddSum hs)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [seriesUpper, Pi.add_apply]
    ring
  · rw [seriesLower]
    ring

/-- The delay equation of the lower series: `(s * seriesLower s)' = seriesUpper (s - 1)` for
`2 < s`. -/
theorem hasDerivAt_mul_seriesLower {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * seriesLower x) (seriesUpper (s - 1)) s := by
  have h := (hasDerivAt_id' s).sub (hasDerivAt_mul_evenSum hs)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [seriesLower, Pi.sub_apply]
    ring
  · rw [seriesUpper]
    ring

/-- The function `s * seriesUpper s` is constant on `[1, 3]`. -/
theorem mul_seriesUpper_of_le_three {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) :
    s * seriesUpper s = 3 * seriesUpper 3 := by
  have h0 : 0 < s := by linarith
  have hterm : ∀ k : ℕ, s * sieveIter (2 * k + 1) s =
      3 * sieveIter (2 * k + 1) 3 + if k = 0 then 3 - s else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mul_zero, zero_add, mul_sieveIter_one h0 h3, sieveIter_one_of_three_le le_rfl]
      simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have e : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
      have hcut : iterCut (2 * j + 1 + 2) = 3 := iterCut_odd j
      have h := mul_sieveIter_of_le (2 * j + 1) h0 (by rw [hcut]; exact h3)
      rw [hcut] at h
      rw [e, h]
      simp
  have hsum := ((summable_sieveIter_odd (by norm_num : (1 : ℝ) ≤ 3)).hasSum.mul_left 3).add
    (hasSum_ite_eq 0 (3 - s))
  have htsum : s * oddSum s = 3 * oddSum 3 + (3 - s) := by
    rw [oddSum, ← tsum_mul_left, tsum_congr hterm]
    exact hsum.tsum_eq
  rw [seriesUpper, seriesUpper]
  linarith

end LeanSieve.LinearSieve
