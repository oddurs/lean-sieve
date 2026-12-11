/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.Adjoint
public import LeanSieve.LinearSieve.Monotone
public import LeanSieve.LinearSieve.Series

/-!
# The series are the linear sieve functions

Let `A` be `seriesUpper` and `B` be `seriesLower`. Let `(F, f)` be a linear sieve pair,
`Challenge.IsLinearSievePair F f`. This file proves `F = A` on `[1, ∞)` and `f = B` on
`[2, ∞)`. The constant `2 * exp γ` of the pair enters the proof of the linear sieve here.

## Main results

* `seriesLower_two`: `B 2 = 0`.
* `adjoint_identity_add`: for a linear sieve pair and `2 ≤ s`,
  `s * p s * (F s + f s) + ∫ x in (s - 1)..s, p (x + 1) * (F x + f x) = 2`. Here `p` is
  `sieveAdjoint`.
* `three_mul_seriesUpper_three`: `3 * A 3 = 2 * exp γ`.
* `eq_seriesUpper`, `eq_seriesLower`: `F s = A s` for `1 ≤ s` and `f s = B s` for `2 ≤ s`.
* `one_le_F_of_pos`, `f_le_one_of_pos`: `f s ≤ 1 ≤ F s` for `0 < s`.
* `F_sub_one_le`, `one_sub_f_le`, `F_sub_f_le`: `F s - 1`, `1 - f s` and `F s - f s` are at
  most explicit multiples of `weight s`.
* `tendsto_F_atTop`, `tendsto_f_atTop`: `F` and `f` tend to 1 at infinity.

## Method

The inner product method for a delay-differential equation, with the two adjoint functions
of the linear sieve.

The difference `Q = A - B` satisfies `(s * Q s)' = -Q (s - 1)` for `3 < s`. The adjoint
function is `s - 1`: the function `(s - 1) * s * Q s - ∫ x in (s - 1)..s, x * Q x` is
constant on `[3, ∞)`. Its limit is 0, because `Q` is at most a multiple of `weight`. On
`[2, 3]` the equations give `s * A s = 3 * A 3` and `(s * B s)' = 3 * A 3 / (s - 1)`, and the
value at 3 becomes `-2 * B 2`. So `B 2 = 0`.

Then `A` and `B` extend to a pair `(gluedUpper, gluedLower)` on `(0, ∞)` that satisfies each
condition of a linear sieve pair with the constant `3 * A 3` in place of `2 * exp γ`. A
multiple of this pair by a constant `k` is a linear sieve pair. For a linear sieve pair the
sum `P = F + f` satisfies `(s * P s)' = P (s - 1)` for `2 < s`, `s ≠ 3`. The adjoint function
is `p`: the function `s * p s * P s + ∫ x in (s - 1)..s, p (x + 1) * P x` is constant on
`[2, ∞)`. Its value at 2 is `2 * exp γ * p 1 = 2`. For the multiple of the glued pair its
limit is `2 * k`. So `k = 1`, and `3 * A 3 = 2 * exp γ`. The uniqueness of the linear sieve
pair gives the two equalities.

The proofs were written for the plan of this project. No text was read for them.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology intervalIntegral MeasureTheory

/-! ### Bounds and limits of the series -/

theorem one_le_seriesUpper {s : ℝ} (hs : 0 < s) : 1 ≤ seriesUpper s := by
  rw [seriesUpper]
  linarith [oddSum_nonneg hs]

theorem seriesLower_le_one {s : ℝ} (hs : 0 < s) : seriesLower s ≤ 1 := by
  rw [seriesLower]
  linarith [evenSum_nonneg hs]

theorem tendsto_weight : Tendsto weight atTop (𝓝 0) :=
  squeeze_zero (fun s => (weight_pos s).le) weight_le_exp_neg tendsto_exp_neg_atTop_nhds_zero

theorem tendsto_oddSum : Tendsto oddSum atTop (𝓝 0) := by
  have h := tendsto_weight.const_mul (2 * exp 2 / (1 - weightConst ^ 2))
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with s hs using oddSum_nonneg (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with s hs using oddSum_le hs

theorem tendsto_evenSum : Tendsto evenSum atTop (𝓝 0) := by
  have h := tendsto_weight.const_mul (2 * exp 2 * weightConst / (1 - weightConst ^ 2))
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 2] with s hs using evenSum_nonneg (by linarith)
  · filter_upwards [eventually_ge_atTop 2] with s hs using evenSum_le hs

theorem tendsto_seriesUpper : Tendsto seriesUpper atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_oddSum
  rw [add_zero] at h
  exact h

theorem tendsto_seriesLower : Tendsto seriesLower atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_evenSum
  rw [sub_zero] at h
  exact h

/-! ### The value of the lower series at 2 -/

/-- The function `x * (A x - B x)`. -/
noncomputable def diffMul (x : ℝ) : ℝ := x * (seriesUpper x - seriesLower x)

/-- The constant in the bound for `A - B`. -/
noncomputable def diffConst : ℝ :=
  2 * exp 2 / (1 - weightConst ^ 2) + 2 * exp 2 * weightConst / (1 - weightConst ^ 2)

theorem diffConst_eq : diffConst = 2 * exp 2 / (1 - weightConst) := by
  have h1 : 1 - weightConst ≠ 0 := by linarith [weightConst_lt_one]
  have h2 : 1 + weightConst ≠ 0 := by linarith [weightConst_pos]
  rw [diffConst, show 1 - weightConst ^ 2 = (1 - weightConst) * (1 + weightConst) by ring]
  field_simp

theorem diffConst_nonneg : 0 ≤ diffConst := by
  rw [diffConst_eq]
  exact div_nonneg (by positivity) (by linarith [weightConst_lt_one])

theorem seriesUpper_sub_seriesLower_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ seriesUpper x - seriesLower x := by
  linarith [one_le_seriesUpper hx, seriesLower_le_one hx]

theorem seriesUpper_sub_seriesLower_le {x : ℝ} (hx : 2 ≤ x) :
    seriesUpper x - seriesLower x ≤ diffConst * weight x := by
  rw [seriesUpper, seriesLower, diffConst, add_mul]
  linarith [oddSum_le (by linarith : (1 : ℝ) ≤ x), evenSum_le hx]

theorem diffMul_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ diffMul x :=
  mul_nonneg hx.le (seriesUpper_sub_seriesLower_nonneg hx)

theorem diffMul_le {x : ℝ} (hx : 2 ≤ x) : diffMul x ≤ diffConst * (x * exp (-x)) := by
  have h0 : 0 ≤ x := by linarith
  have h1 := mul_le_mul_of_nonneg_left ((seriesUpper_sub_seriesLower_le hx).trans
    (mul_le_mul_of_nonneg_left (weight_le_exp_neg x) diffConst_nonneg)) h0
  rw [diffMul]
  linarith

theorem continuousOn_diffMul : ContinuousOn diffMul (Ici 2) :=
  continuousOn_id.mul ((continuousOn_seriesUpper.mono
    (Ici_subset_Ici.2 (by norm_num))).sub continuousOn_seriesLower)

theorem hasDerivAt_diffMul {s : ℝ} (hs : 3 < s) :
    HasDerivAt diffMul (seriesLower (s - 1) - seriesUpper (s - 1)) s := by
  refine ((hasDerivAt_mul_seriesUpper hs).sub
    (hasDerivAt_mul_seriesLower (by linarith))).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  simp only [diffMul, Pi.sub_apply]
  ring

theorem hasDerivAt_diffMul_of_lt_three {s : ℝ} (h2 : 2 < s) (h3 : s < 3) :
    HasDerivAt diffMul (-(3 * seriesUpper 3 / (s - 1))) s := by
  have hA : HasDerivAt (fun x => x * seriesUpper x) 0 s := by
    refine (hasDerivAt_const s (3 * seriesUpper 3)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h2 h3] with x hx
    exact mul_seriesUpper_of_le_three (by linarith [hx.1]) hx.2.le
  have e : seriesUpper (s - 1) = 3 * seriesUpper 3 / (s - 1) :=
    eq_div_of_mul_eq (by linarith : (0 : ℝ) < s - 1).ne' (by
      rw [mul_comm]
      exact mul_seriesUpper_of_le_three (by linarith) (by linarith))
  refine ((hA.sub (hasDerivAt_mul_seriesLower h2)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)).congr_deriv (by rw [e, zero_sub])
  simp only [diffMul, Pi.sub_apply]
  ring

/-- The lower series vanishes at 2. The proof is the inner product method for
`seriesUpper - seriesLower` with the adjoint function `s - 1`. -/
theorem seriesLower_two : seriesLower 2 = 0 := by
  set c : ℝ := 3 * seriesUpper 3 with hc
  set ψ : ℝ → ℝ := fun x => diffMul (max x 2) with hψ
  have hψc : Continuous ψ :=
    continuousOn_diffMul.comp_continuous (continuous_id.max continuous_const) fun x =>
      le_max_right x 2
  have hψe : ∀ x, 2 ≤ x → ψ x = diffMul x := fun x hx => by simp only [hψ, max_eq_left hx]
  set Ψ : ℝ → ℝ := fun t => ∫ x in (2 : ℝ)..t, ψ x with hΨ
  have hΨd : ∀ t, HasDerivAt Ψ (ψ t) t := fun t =>
    (hψc.integral_hasStrictDerivAt 2 t).hasDerivAt
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hΨd t).continuousAt
  set J : ℝ → ℝ := fun t => (t - 1) * diffMul t - (Ψ t - Ψ (t - 1)) with hJ
  have hJc : ContinuousOn J (Ici 3) :=
    ((continuous_id.sub continuous_const).continuousOn.mul
      (continuousOn_diffMul.mono (Ici_subset_Ici.2 (by norm_num)))).sub
      (hΨc.sub (hΨc.comp (continuous_sub_right 1))).continuousOn
  have hJd : ∀ t, 3 < t → HasDerivAt J 0 t := by
    intro t ht
    have d1 := ((hasDerivAt_id' t).sub_const 1).mul (hasDerivAt_diffMul ht)
    have d2 := (hΨd t).sub ((hΨd (t - 1)).comp_sub_const t 1)
    refine (d1.sub d2).congr_deriv ?_
    rw [hψe t (by linarith), hψe (t - 1) (by linarith),
      show diffMul (t - 1) = (t - 1) * (seriesUpper (t - 1) - seriesLower (t - 1)) from rfl]
    ring
  have hJconst : ∀ t, 3 ≤ t → J t = J 3 := fun t ht =>
    eq_of_hasDerivAt_zero ht (hJc.mono fun x hx => hx.1) fun x hx => hJd x hx.1
  have hJ0 : Tendsto J atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => diffConst * (t ^ 2 * exp (-t)) +
        diffConst * exp 1 * (t * exp (-t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul diffConst).add
        (h1.const_mul (diffConst * exp 1))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 3] with t ht
    have hK := diffConst_nonneg
    have h1 : 0 ≤ (t - 1) * diffMul t :=
      mul_nonneg (by linarith) (diffMul_nonneg (by linarith))
    have h2 : (t - 1) * diffMul t ≤ diffConst * (t ^ 2 * exp (-t)) :=
      calc (t - 1) * diffMul t ≤ t * (diffConst * (t * exp (-t))) :=
            mul_le_mul (by linarith) (diffMul_le (by linarith)) (diffMul_nonneg (by linarith))
              (by linarith)
        _ = diffConst * (t ^ 2 * exp (-t)) := by ring
    have hsub : Ψ t - Ψ (t - 1) = ∫ x in (t - 1)..t, ψ x :=
      integral_interval_sub_left (hψc.intervalIntegrable _ _) (hψc.intervalIntegrable _ _)
    have h3 : ‖∫ x in (t - 1)..t, ψ x‖ ≤
        diffConst * (t * exp (-(t - 1))) * |t - (t - 1)| := by
      refine norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le (by linarith)] at hx
      have hx2 : 2 ≤ x := by linarith [hx.1]
      rw [hψe x hx2, norm_eq_abs, abs_of_nonneg (diffMul_nonneg (by linarith))]
      refine (diffMul_le hx2).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact mul_le_mul hx.2 (exp_le_exp.2 (by linarith [hx.1])) (exp_pos _).le (by linarith)
    have e1 : exp (-(t - 1)) = exp 1 * exp (-t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [sub_sub_cancel, abs_one, mul_one, e1, norm_eq_abs] at h3
    have h4 := abs_le.1 h3
    rw [norm_eq_abs, show J t = (t - 1) * diffMul t - (Ψ t - Ψ (t - 1)) from rfl, hsub, abs_le]
    constructor <;> linarith
  have hJ3 : J 3 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 3] with t ht using (hJconst t ht).symm)) hJ0
  set K : ℝ → ℝ := fun t => (t - 1) * diffMul t - Ψ t + 2 * seriesLower 2 * (t - 2) -
    (c - 2 * seriesLower 2) * (3 - t) with hK
  have hKc : ContinuousOn K (Icc 2 3) :=
    ((((continuous_id.sub continuous_const).continuousOn.mul
      (continuousOn_diffMul.mono Icc_subset_Ici_self)).sub hΨc.continuousOn).add
      (by fun_prop : Continuous fun t : ℝ => 2 * seriesLower 2 * (t - 2)).continuousOn).sub
      (by fun_prop : Continuous fun t : ℝ => (c - 2 * seriesLower 2) * (3 - t)).continuousOn
  have hKd : ∀ t ∈ Ioo (2 : ℝ) 3, HasDerivAt K 0 t := by
    intro t ht
    have d1 := ((hasDerivAt_id' t).sub_const 1).mul
      (hasDerivAt_diffMul_of_lt_three ht.1 ht.2)
    have d2 := ((hasDerivAt_id' t).sub_const 2).const_mul (2 * seriesLower 2)
    have d3 := ((hasDerivAt_id' t).const_sub 3).const_mul (c - 2 * seriesLower 2)
    refine (((d1.sub (hΨd t)).add d2).sub d3).congr_deriv ?_
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    rw [hψe t ht.1.le, mul_neg, mul_div_cancel₀ _ ht1]
    ring
  have hK2 : K 2 = 0 := by
    have hA2 : 2 * seriesUpper 2 = c :=
      mul_seriesUpper_of_le_three (by norm_num) (by norm_num)
    have e : K 2 = (2 - 1) * (2 * (seriesUpper 2 - seriesLower 2)) - (∫ x in (2 : ℝ)..2, ψ x) +
        2 * seriesLower 2 * (2 - 2) - (c - 2 * seriesLower 2) * (3 - 2) := rfl
    rw [e, integral_same]
    linarith
  have hK3 : K 3 = 2 * seriesLower 2 := by
    have e2 : Ψ (3 - 1) = 0 := by
      rw [show (3 : ℝ) - 1 = 2 by norm_num]
      exact integral_same
    have e : K 3 = J 3 + (Ψ 3 - Ψ (3 - 1)) - Ψ 3 + 2 * seriesLower 2 * (3 - 2) -
        (c - 2 * seriesLower 2) * (3 - 3) := by
      simp only [hK, hJ]
      ring
    rw [e, hJ3, e2]
    ring
  have h := eq_of_hasDerivAt_zero (by norm_num : (2 : ℝ) ≤ 3) hKc hKd
  rw [hK2, hK3] at h
  linarith

/-! ### The adjoint identity of the sum -/

variable {F f : ℝ → ℝ}

/-- The delay equation of `P = F + f`: `(s P s)' = P (s - 1)` for `2 < s`, `s ≠ 3`. -/
theorem hasDerivAt_mul_add (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs2 : 2 < s)
    (hs3 : s ≠ 3) : HasDerivAt (fun u => u * (F u + f u)) (f (s - 1) + F (s - 1)) s := by
  obtain ⟨-, -, hF, hf, hF', hf'⟩ := h
  have h1 : HasDerivAt (fun u => u * F u) (f (s - 1)) s := by
    rcases lt_or_gt_of_ne hs3 with h3 | h3
    · rw [hf (s - 1) (by linarith) (by linarith)]
      refine (hasDerivAt_const s (2 * exp eulerMascheroniConstant)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs2 h3] with u hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      rw [hF u (by linarith [hu.1]) hu.2.le]
      field_simp
    · exact hF' s h3
  refine (h1.add (hf' s hs2)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp [mul_add]

/-- The adjoint identity of `F + f`. The adjoint function is `sieveAdjoint`. The constant is
`2 * exp γ * sieveAdjoint 1 = 2`. -/
theorem adjoint_identity_add (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 2 ≤ s) :
    s * sieveAdjoint s * (F s + f s) +
      ∫ x in (s - 1)..s, sieveAdjoint (x + 1) * (F x + f x) = 2 := by
  have hpc : ContinuousOn (fun u => sieveAdjoint (u + 1)) (Ioi 0) :=
    continuousOn_sieveAdjoint.comp (continuous_id.add continuous_const).continuousOn fun u hu =>
      mem_Ioi.2 (by linarith [mem_Ioi.1 hu])
  set φ : ℝ → ℝ := fun u => sieveAdjoint (u + 1) * (F u + f u) with hφ
  have hφc : ContinuousOn φ (Ioi 0) := hpc.mul (h.1.add h.2.1)
  have hφi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable φ volume a b := fun a b ha hb =>
    (hφc.mono fun x (hx : x ∈ uIcc a b) =>
      mem_Ioi.2 (lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable
  set Φ : ℝ → ℝ := fun t => ∫ x in (1 : ℝ)..t, φ x with hΦ
  have hΦd : ∀ t, 0 < t → HasDerivAt Φ (φ t) t := fun t ht =>
    integral_hasDerivAt_right (hφi 1 t one_pos ht)
      (hφc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hφc.continuousAt (Ioi_mem_nhds ht))
  set I : ℝ → ℝ := fun t => sieveAdjoint t * (t * (F t + f t)) + (Φ t - Φ (t - 1)) with hI
  have hIc : ContinuousOn I (Ici 2) := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht
    have ht0 : t ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    have c0 : ContinuousAt sieveAdjoint t :=
      continuousOn_sieveAdjoint.continuousAt (Ioi_mem_nhds ht0)
    have c1 : ContinuousAt (fun u => u * (F u + f u)) t :=
      (continuousOn_id.mul (h.1.add h.2.1)).continuousAt (Ioi_mem_nhds ht0)
    have c2 : ContinuousAt Φ t := (hΦd t (by linarith)).continuousAt
    have c3 : ContinuousAt (fun t => Φ (t - 1)) t :=
      ((hΦd (t - 1) (by linarith)).comp_sub_const t 1).continuousAt
    exact ((c0.mul c1).add (c2.sub c3)).continuousWithinAt
  have hId : ∀ t, 2 < t → t ≠ 3 → HasDerivAt I 0 t := by
    intro t ht ht3
    have ht0 : t ≠ 0 := by linarith
    have d1 := (hasDerivAt_sieveAdjoint (by linarith : 0 < t)).mul (hasDerivAt_mul_add h ht ht3)
    have d2 := (hΦd t (by linarith)).sub ((hΦd (t - 1) (by linarith)).comp_sub_const t 1)
    have e : φ (t - 1) = sieveAdjoint t * (F (t - 1) + f (t - 1)) := by
      simp only [hφ, sub_add_cancel]
    refine (d1.add d2).congr_deriv ?_
    rw [e, show φ t = sieveAdjoint (t + 1) * (F t + f t) from rfl]
    field_simp
    ring
  have hI2 : I 2 = 2 := by
    have hp : ∫ x in (1 : ℝ)..2, -sieveAdjoint (x + 1) / x =
        sieveAdjoint 2 - sieveAdjoint 1 := by
      refine integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
      · rw [uIcc_of_le (by norm_num)] at hx
        exact hasDerivAt_sieveAdjoint (by linarith [hx.1])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by norm_num)]
        exact (hpc.neg.div continuousOn_id fun x hx => (mem_Ioi.1 hx).ne').mono fun x hx =>
          mem_Ioi.2 (by linarith [hx.1])
    have hc : ∫ x in (1 : ℝ)..2, φ x = ∫ x in (1 : ℝ)..2,
        -(2 * exp eulerMascheroniConstant) * (-sieveAdjoint (x + 1) / x) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      simp only [hφ]
      rw [h.2.2.1 x (by linarith [hx.1]) (by linarith [hx.2]),
        h.2.2.2.1 x (by linarith [hx.1]) hx.2]
      field_simp
      ring
    have e : I 2 = sieveAdjoint 2 * (2 * (F 2 + f 2)) +
        ((∫ x in (1 : ℝ)..2, φ x) - ∫ x in (1 : ℝ)..(2 - 1), φ x) := rfl
    have hγ : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e, show (2 : ℝ) - 1 = 1 by norm_num, integral_same, hc, intervalIntegral.integral_const_mul,
      hp, h.2.2.1 2 two_pos (by norm_num), h.2.2.2.1 2 two_pos le_rfl, sieveAdjoint_one]
    linear_combination 2 * hγ
  have hI3 : I 3 = 2 := by
    rw [← hI2]
    exact eq_of_hasDerivAt_zero (by norm_num) (hIc.mono fun x hx => hx.1)
      fun x hx => hId x hx.1 hx.2.ne
  have hIs : I s = 2 := by
    rcases le_total s 3 with hs3 | hs3
    · rw [← hI2]
      exact eq_of_hasDerivAt_zero hs (hIc.mono fun x hx => hx.1)
        fun x hx => hId x hx.1 (hx.2.trans_le hs3).ne
    · rw [← hI3]
      exact eq_of_hasDerivAt_zero hs3 (hIc.mono fun x hx => (by norm_num : (2 : ℝ) ≤ 3).trans hx.1)
        fun x hx => hId x (by linarith [hx.1]) hx.1.ne'
  have hsub : Φ s - Φ (s - 1) = ∫ x in (s - 1)..s, φ x :=
    integral_interval_sub_left (hφi 1 s one_pos (by linarith)) (hφi 1 (s - 1) one_pos (by linarith))
  have e : I s = sieveAdjoint s * (s * (F s + f s)) + (Φ s - Φ (s - 1)) := rfl
  rw [← hsub]
  linarith

/-! ### The glued pair -/

/-- The upper series, with the continuation `3 * seriesUpper 3 / s` below 1. -/
noncomputable def gluedUpper (s : ℝ) : ℝ := max s 1 * seriesUpper (max s 1) / s

/-- The lower series, with the constant continuation below 2. -/
noncomputable def gluedLower (s : ℝ) : ℝ := seriesLower (max s 2)

theorem gluedUpper_of_one_le {s : ℝ} (hs : 1 ≤ s) : gluedUpper s = seriesUpper s := by
  rw [gluedUpper, max_eq_left hs, mul_div_cancel_left₀ _ (by linarith : s ≠ 0)]

theorem gluedUpper_of_le_three {s : ℝ} (h3 : s ≤ 3) :
    gluedUpper s = 3 * seriesUpper 3 / s := by
  rw [gluedUpper, mul_seriesUpper_of_le_three (le_max_right s 1) (max_le h3 (by norm_num))]

theorem gluedLower_of_two_le {s : ℝ} (hs : 2 ≤ s) : gluedLower s = seriesLower s := by
  rw [gluedLower, max_eq_left hs]

theorem gluedLower_of_le_two {s : ℝ} (hs : s ≤ 2) : gluedLower s = 0 := by
  rw [gluedLower, max_eq_right hs, seriesLower_two]

theorem continuousOn_gluedUpper : ContinuousOn gluedUpper (Ioi 0) :=
  ((continuous_id.max continuous_const).continuousOn.mul
    (continuousOn_seriesUpper.comp (continuous_id.max continuous_const).continuousOn
      fun x _ => le_max_right x 1)).div continuousOn_id fun _ hx => (mem_Ioi.1 hx).ne'

theorem continuous_gluedLower : Continuous gluedLower :=
  continuousOn_seriesLower.comp_continuous (continuous_id.max continuous_const) fun x =>
    le_max_right x 2

theorem tendsto_gluedUpper : Tendsto gluedUpper atTop (𝓝 1) :=
  tendsto_seriesUpper.congr' (by
    filter_upwards [eventually_ge_atTop 1] with s hs using (gluedUpper_of_one_le hs).symm)

theorem tendsto_gluedLower : Tendsto gluedLower atTop (𝓝 1) :=
  tendsto_seriesLower.congr' (by
    filter_upwards [eventually_ge_atTop 2] with s hs using (gluedLower_of_two_le hs).symm)

/-- A multiple of the glued pair is a linear sieve pair, when the multiple has the correct
value on `(0, 3]`. -/
theorem isLinearSievePair_const_mul_glued {k : ℝ}
    (hk : k * (3 * seriesUpper 3) = 2 * exp eulerMascheroniConstant) :
    Challenge.IsLinearSievePair (fun s => k * gluedUpper s) (fun s => k * gluedLower s) := by
  refine ⟨continuousOn_const.mul continuousOn_gluedUpper,
    (continuous_const.mul continuous_gluedLower).continuousOn, fun s _ h3 => ?_,
    fun s _ h2 => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · change k * gluedUpper s = _
    rw [gluedUpper_of_le_three h3, ← hk]
    ring
  · change k * gluedLower s = 0
    rw [gluedLower_of_le_two h2, mul_zero]
  · change HasDerivAt (fun u => u * (k * gluedUpper u)) (k * gluedLower (s - 1)) s
    rw [gluedLower_of_two_le (by linarith)]
    refine ((hasDerivAt_mul_seriesUpper hs).const_mul k).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [gluedUpper_of_one_le (by linarith [mem_Ioi.1 hu])]
    ring
  · change HasDerivAt (fun u => u * (k * gluedLower u)) (k * gluedUpper (s - 1)) s
    rw [gluedUpper_of_one_le (by linarith)]
    refine ((hasDerivAt_mul_seriesLower hs).const_mul k).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [gluedLower_of_two_le (mem_Ioi.1 hu).le]
    ring

/-- The constant of the upper series: `3 * seriesUpper 3 = 2 * exp γ`. The proof is the inner
product method for `F + f` with the adjoint function `sieveAdjoint`. -/
theorem three_mul_seriesUpper_three :
    3 * seriesUpper 3 = 2 * exp eulerMascheroniConstant := by
  have hc : 0 < 3 * seriesUpper 3 := by linarith [one_le_seriesUpper three_pos]
  set k : ℝ := 2 * exp eulerMascheroniConstant / (3 * seriesUpper 3) with hkdef
  have hk : k * (3 * seriesUpper 3) = 2 * exp eulerMascheroniConstant :=
    div_mul_cancel₀ _ hc.ne'
  have hpair := isLinearSievePair_const_mul_glued hk
  set M : ℝ := 2 * (k * gluedUpper 2) with hM
  have h1 : Tendsto (fun s => s * sieveAdjoint s * (k * gluedUpper s + k * gluedLower s))
      atTop (𝓝 (1 * (k * 1 + k * 1))) :=
    tendsto_mul_sieveAdjoint.mul
      ((tendsto_gluedUpper.const_mul k).add (tendsto_gluedLower.const_mul k))
  have h2 : Tendsto (fun s : ℝ => ∫ x in (s - 1)..s,
      sieveAdjoint (x + 1) * (k * gluedUpper x + k * gluedLower x)) atTop (𝓝 0) := by
    have hb : Tendsto (fun s : ℝ => M / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 3] with s hs
    have h3 : ‖∫ x in (s - 1)..s,
        sieveAdjoint (x + 1) * (k * gluedUpper x + k * gluedLower x)‖ ≤
        M / s * |s - (s - 1)| := by
      refine norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hl : 0 ≤ k * gluedLower x := f_nonneg_of_pos hpair hx0
      have hlt : k * gluedLower x < k * gluedUpper x := f_lt_F hpair hx0
      have hu : k * gluedUpper x ≤ k * gluedUpper 2 :=
        F_antitoneOn_Ioi hpair (mem_Ioi.2 two_pos) (mem_Ioi.2 hx0) (by linarith [hx.1])
      have hp0 := sieveAdjoint_nonneg (x + 1)
      have hp1 : sieveAdjoint (x + 1) ≤ 1 / s :=
        (sieveAdjoint_le (by linarith)).trans
          (one_div_le_one_div_of_le (by linarith) (by linarith [hx.1]))
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (by linarith))]
      calc sieveAdjoint (x + 1) * (k * gluedUpper x + k * gluedLower x) ≤ 1 / s * M :=
            mul_le_mul hp1 (by linarith) (by linarith) (by positivity)
        _ = M / s := by ring
    rwa [sub_sub_cancel, abs_one, mul_one] at h3
  have h3 := h1.add h2
  have h4 : Tendsto (fun s => s * sieveAdjoint s * (k * gluedUpper s + k * gluedLower s) +
      ∫ x in (s - 1)..s, sieveAdjoint (x + 1) * (k * gluedUpper x + k * gluedLower x))
      atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with s hs using
        (adjoint_identity_add hpair hs).symm)
  have h5 := tendsto_nhds_unique h3 h4
  have hk1 : k = 1 := by linarith
  rw [← hk, hk1, one_mul]

/-- The glued pair is a linear sieve pair. -/
theorem isLinearSievePair_glued : Challenge.IsLinearSievePair gluedUpper gluedLower := by
  have h := isLinearSievePair_const_mul_glued (k := 1)
    (by rw [one_mul, three_mul_seriesUpper_three])
  simpa only [one_mul] using h

/-! ### The identification -/

/-- The upper function of the linear sieve is the upper series on `[1, ∞)`. -/
theorem eq_seriesUpper (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 1 ≤ s) :
    F s = seriesUpper s := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := isLinearSievePair_glued
  rw [← gluedUpper_of_one_le hs]
  exact (pair_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 g1 g2 g3 g4 g5 g6
    (by linarith)).1

/-- The lower function of the linear sieve is the lower series on `[2, ∞)`. -/
theorem eq_seriesLower (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 2 ≤ s) :
    f s = seriesLower s := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := isLinearSievePair_glued
  rw [← gluedLower_of_two_le hs]
  exact (pair_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 g1 g2 g3 g4 g5 g6
    (by linarith)).2

/-- The upper function is at least 1. -/
theorem one_le_F_of_pos (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 0 < s) :
    1 ≤ F s := by
  have h1 := F_antitoneOn_Ioi h (mem_Ioi.2 hs) (mem_Ioi.2 (lt_max_of_lt_left hs))
    (le_max_left s 1)
  rw [eq_seriesUpper h (le_max_right s 1)] at h1
  exact (one_le_seriesUpper (lt_max_of_lt_left hs)).trans h1

/-- The lower function is at most 1. -/
theorem f_le_one_of_pos (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 0 < s) :
    f s ≤ 1 := by
  rcases le_total s 2 with h2 | h2
  · rw [h.2.2.2.1 s hs h2]
    exact zero_le_one
  · rw [eq_seriesLower h h2]
    exact seriesLower_le_one hs

/-- The bound for `F - 1`, with `h = weight` and `α = weightConst`. -/
theorem F_sub_one_le (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 1 ≤ s) :
    F s - 1 ≤ 2 * exp 2 / (1 - weightConst ^ 2) * weight s := by
  rw [eq_seriesUpper h hs, seriesUpper, add_sub_cancel_left]
  exact oddSum_le hs

/-- The bound for `1 - f`, with `h = weight` and `α = weightConst`. -/
theorem one_sub_f_le (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 2 ≤ s) :
    1 - f s ≤ 2 * exp 2 * weightConst / (1 - weightConst ^ 2) * weight s := by
  rw [eq_seriesLower h hs, seriesLower, sub_sub_cancel]
  exact evenSum_le hs

/-- The bound for `F - f`. With `weight_le_exp_neg` the difference is at most
`2 * exp 2 / (1 - α) * exp (-s)`. -/
theorem F_sub_f_le (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 2 ≤ s) :
    F s - f s ≤ 2 * exp 2 / (1 - weightConst) * weight s := by
  rw [eq_seriesUpper h (by linarith), eq_seriesLower h hs, ← diffConst_eq]
  exact seriesUpper_sub_seriesLower_le hs

/-- The upper function tends to 1 at infinity. -/
theorem tendsto_F_atTop (h : Challenge.IsLinearSievePair F f) : Tendsto F atTop (𝓝 1) :=
  tendsto_seriesUpper.congr' (by
    filter_upwards [eventually_ge_atTop 1] with s hs using (eq_seriesUpper h hs).symm)

/-- The lower function tends to 1 at infinity. -/
theorem tendsto_f_atTop (h : Challenge.IsLinearSievePair F f) : Tendsto f atTop (𝓝 1) :=
  tendsto_seriesLower.congr' (by
    filter_upwards [eventually_ge_atTop 2] with s hs using (eq_seriesLower h hs).symm)

end LeanSieve.LinearSieve
