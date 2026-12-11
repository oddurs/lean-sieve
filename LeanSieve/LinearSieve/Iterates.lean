/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.Weight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The functions `f_n` of the linear sieve

The linear sieve functions are the sums `F = 1 + ∑ f_n` over odd `n` and `f = 1 - ∑ f_n` over
even `n`. The functions `f_n` are

* `s * f_1 s = 3 - s` for `1 ≤ s ≤ 3`, and `f_1 s = 0` for `3 ≤ s`,
* `s * f_n s = ∫ t in Ioi s, f_(n-1) (t - 1)` for even `n` and `2 ≤ s`, and for odd `n ≥ 3`
  and `3 ≤ s`,
* `s * f_n s = 3 * f_n 3` for odd `n ≥ 3` and `1 ≤ s ≤ 3`.

Here `sieveIter n` is `f_n`. The definition has one formula for `n ≥ 2`:
`s * f_n s = ∫ t in Ioi (max s c), f_(n-1) (t - 1)` with `c = iterCut n`, which is 2 for even
`n` and 3 for odd `n`. The source defines `f_n s` for `s ≥ iterDom n` only, which is 2 for
even `n` and 1 for odd `n`. The definition here has a value for each `s`, and `sieveIter 0`
is zero. The theorems use `sieveIter 0` nowhere.

## Main results

* `mul_sieveIter_one`, `sieveIter_one_of_three_le`, `mul_sieveIter`, `mul_sieveIter_of_le`:
  the defining equations.
* `continuousOn_sieveIter`, `sieveIter_nonneg`, `antitoneOn_sieveIter`: for `1 ≤ n`, the
  function `f_n` is continuous, nonnegative and antitone on `(0, ∞)`.
* `sieveIter_le`: `f_n s ≤ 2 * exp 2 * α ^ (n - 1) * h s` for `1 ≤ n` and `iterDom n ≤ s`.
  Here `h` is `weight` and `α` is `weightConst`, and `α < 961 / 1000`.
* `integrableOn_sieveIter_sub_one`: `f_n (t - 1)` is integrable on `(c, ∞)` for
  `iterDom n + 1 ≤ c`.
* `hasDerivAt_mul_sieveIter`: `(s * f_n s)' = -f_(n-1) (s - 1)` for `2 ≤ n` and
  `iterCut n < s`.

## Method

The definition of `f_n` is in Section 2.1 of M. Bordignon, D. R. Johnston and
V. Starichkova, *An explicit version of Chen's theorem and the linear sieve*,
arXiv:2207.09452. The bound is the second lemma of that section, with `c_n = 0.9607`. The
text attributes the bound to Lemma 9.7 of M. B. Nathanson, *Additive Number Theory: The
Classical Bases*, and gives no proof. This project did not read that book. The proof here is
the induction on `n` with the two bounds on the tail integral of the weight,
`weightTail_le` and `weightTail_three_le`. The first remark of Section 2.3 of the text names
this argument.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology MeasureTheory

/-! ### Tail integrals -/

section Tail

variable {g : ℝ → ℝ} {c : ℝ}

/-- A tail integral is the whole integral minus the integral over an interval. -/
theorem integral_Ioi_eq_sub (hg : IntegrableOn g (Ioi c)) {x : ℝ} (hx : c ≤ x) :
    ∫ t in Ioi x, g t =
      (∫ t in Ioi c, g t) - ∫ t in c..x, (Ioi c).indicator g t := by
  have hi : Integrable ((Ioi c).indicator g) := hg.integrable_indicator measurableSet_Ioi
  have h := intervalIntegral.integral_interval_add_Ioi (a := c) (b := x) hi.integrableOn
    hi.integrableOn
  have e1 : ∫ t in Ioi x, (Ioi c).indicator g t = ∫ t in Ioi x, g t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      indicator_of_mem (mem_Ioi.2 (hx.trans_lt ht)) g
  have e2 : ∫ t in Ioi c, (Ioi c).indicator g t = ∫ t in Ioi c, g t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => indicator_of_mem ht g
  rw [e1, e2] at h
  linarith

/-- A tail integral is continuous in the lower end. -/
theorem continuous_integral_Ioi_max (hg : IntegrableOn g (Ioi c)) :
    Continuous fun s => ∫ t in Ioi (max s c), g t := by
  have hi : Integrable ((Ioi c).indicator g) := hg.integrable_indicator measurableSet_Ioi
  have h : (fun s => ∫ t in Ioi (max s c), g t) = fun s =>
      (∫ t in Ioi c, g t) - ∫ t in c..max s c, (Ioi c).indicator g t :=
    funext fun s => integral_Ioi_eq_sub hg (le_max_right s c)
  rw [h]
  exact continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) c).comp (continuous_id.max continuous_const))

/-- The derivative of a tail integral in the lower end. -/
theorem hasDerivAt_integral_Ioi (hg : IntegrableOn g (Ioi c)) (hc : ContinuousOn g (Ioi c))
    {s : ℝ} (hs : c < s) : HasDerivAt (fun x => ∫ t in Ioi x, g t) (-g s) s := by
  have hi : Integrable ((Ioi c).indicator g) := hg.integrable_indicator measurableSet_Ioi
  have hev : (Ioi c).indicator g =ᶠ[𝓝 s] g :=
    eventually_of_mem (Ioi_mem_nhds hs) fun t ht => indicator_of_mem ht g
  have hcont : ContinuousAt ((Ioi c).indicator g) s :=
    (hc.continuousAt (Ioi_mem_nhds hs)).congr hev.symm
  have h1 : HasDerivAt (fun x => ∫ t in c..x, (Ioi c).indicator g t)
      ((Ioi c).indicator g s) s :=
    intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
      (hi.aestronglyMeasurable.stronglyMeasurableAtFilter) hcont
  rw [indicator_of_mem (mem_Ioi.2 hs)] at h1
  refine (h1.const_sub (∫ t in Ioi c, g t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact integral_Ioi_eq_sub hg (mem_Ioi.1 hx).le

end Tail

/-! ### The definition -/

/-- The point where the integral equation of `f_n` starts: 2 for even `n`, 3 for odd `n`. -/
noncomputable def iterCut (n : ℕ) : ℝ := if Even n then 2 else 3

/-- The left end of the domain of `f_n` in the source: 2 for even `n`, 1 for odd `n`. -/
noncomputable def iterDom (n : ℕ) : ℝ := if Even n then 2 else 1

/-- The functions `f_n` of the linear sieve. The function `sieveIter 0` is zero and has no
meaning. -/
noncomputable def sieveIter : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun s => (3 - min s 3) / s
  | n + 2 => fun s => (∫ t in Ioi (max s (iterCut (n + 2))), sieveIter (n + 1) (t - 1)) / s

theorem iterCut_succ (n : ℕ) : iterCut (n + 1) = iterDom n + 1 := by
  by_cases h : Even n <;> simp [iterCut, iterDom, Nat.even_add_one, h] <;> norm_num

theorem two_le_iterCut (n : ℕ) : 2 ≤ iterCut n := by
  unfold iterCut
  split_ifs <;> norm_num

theorem one_le_iterDom (n : ℕ) : 1 ≤ iterDom n := by
  unfold iterDom
  split_ifs <;> norm_num

theorem iterDom_le_iterCut (n : ℕ) : iterDom n ≤ iterCut n := by
  unfold iterDom iterCut
  split_ifs <;> norm_num

theorem sieveIter_one (s : ℝ) : sieveIter 1 s = (3 - min s 3) / s := by
  rw [sieveIter]

theorem sieveIter_add_two (n : ℕ) (s : ℝ) : sieveIter (n + 2) s =
    (∫ t in Ioi (max s (iterCut (n + 2))), sieveIter (n + 1) (t - 1)) / s := by
  rw [sieveIter]

/-- The first function on `(0, 3]`. -/
theorem mul_sieveIter_one {s : ℝ} (h0 : 0 < s) (h3 : s ≤ 3) : s * sieveIter 1 s = 3 - s := by
  rw [sieveIter_one, min_eq_left h3, mul_div_cancel₀ _ h0.ne']

/-- The first function on `[3, ∞)`. -/
theorem sieveIter_one_of_three_le {s : ℝ} (h3 : 3 ≤ s) : sieveIter 1 s = 0 := by
  rw [sieveIter_one, min_eq_right h3, sub_self, zero_div]

/-- The integral equation of `f_n` for `2 ≤ n`, to the right of `iterCut n`. -/
theorem mul_sieveIter (n : ℕ) {s : ℝ} (hs : iterCut (n + 2) ≤ s) :
    s * sieveIter (n + 2) s = ∫ t in Ioi s, sieveIter (n + 1) (t - 1) := by
  have h0 : s ≠ 0 := by linarith [two_le_iterCut (n + 2)]
  rw [sieveIter_add_two, max_eq_left hs, mul_div_cancel₀ _ h0]

/-- The function `s * f_n s` is constant to the left of `iterCut n`, for `2 ≤ n`. -/
theorem mul_sieveIter_of_le (n : ℕ) {s : ℝ} (h0 : 0 < s) (hs : s ≤ iterCut (n + 2)) :
    s * sieveIter (n + 2) s = iterCut (n + 2) * sieveIter (n + 2) (iterCut (n + 2)) := by
  have hc : iterCut (n + 2) ≠ 0 := by linarith [two_le_iterCut (n + 2)]
  rw [sieveIter_add_two, sieveIter_add_two, max_eq_right hs, max_self, mul_div_cancel₀ _ h0.ne',
    mul_div_cancel₀ _ hc]

/-! ### The bound -/

/-- The two bounds on the tail integral of the weight, in one statement. -/
theorem weightTail_max_le {n : ℕ} {s : ℝ} (hs : iterDom n ≤ s) :
    weightTail (max s (iterCut n)) ≤ weightConst * (s * weight s) := by
  by_cases h : Even n
  · simp only [iterDom, iterCut, h, ↓reduceIte] at hs ⊢
    rw [max_eq_left hs]
    exact weightTail_le hs
  · simp only [iterDom, iterCut, h, ↓reduceIte] at hs ⊢
    rcases le_total 3 s with h3 | h3
    · rw [max_eq_left h3]
      exact weightTail_le (by linarith)
    · rw [max_eq_right h3]
      exact weightTail_three_le hs h3

/-- The bound for the first function. -/
theorem sieveIter_one_le {s : ℝ} (hs : 1 ≤ s) : sieveIter 1 s ≤ 2 * exp 2 * weight s := by
  have h0 : 0 < s := by linarith
  have h22 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  rw [sieveIter_one]
  rcases le_total s 2 with h2 | h2
  · rw [weight_of_le_two h2, min_eq_left (by linarith), div_le_iff₀ h0,
      show 2 * exp 2 * exp (-2) * s = 2 * s by linear_combination 2 * s * h22]
    linarith
  rcases le_total s 3 with h3 | h3
  · have he : exp 2 * exp (-s) = exp (2 - s) := by rw [← exp_add]; congr 1
    have h1 := add_one_le_exp (2 - s)
    rw [weight_of_two_le_of_le_three h2 h3, min_eq_left h3, div_le_iff₀ h0,
      show 2 * exp 2 * exp (-s) * s = 2 * s * exp (2 - s) by linear_combination 2 * s * he]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * s)]
  · rw [min_eq_right h3, sub_self, zero_div]
    exact mul_nonneg (mul_nonneg zero_le_two (exp_pos _).le) (weight_pos s).le

/-- The properties of `f_(n+1)` that the induction carries. -/
theorem sieveIter_succ_props (n : ℕ) :
    ContinuousOn (sieveIter (n + 1)) (Ioi 0) ∧ (∀ s, 0 < s → 0 ≤ sieveIter (n + 1) s) ∧
      AntitoneOn (sieveIter (n + 1)) (Ioi 0) ∧
      ∀ s, iterDom (n + 1) ≤ s →
        sieveIter (n + 1) s ≤ 2 * exp 2 * weightConst ^ n * weight s := by
  induction n with
  | zero =>
    refine ⟨?_, fun s hs => ?_, fun a ha b _ hab => ?_, fun s hs => ?_⟩
    · have h : sieveIter (0 + 1) = fun s => (3 - min s 3) / s := funext sieveIter_one
      rw [h]
      exact (continuous_const.sub (continuous_id.min continuous_const)).continuousOn.div
        continuousOn_id fun s hs => ne_of_gt hs
    · rw [zero_add, sieveIter_one]
      exact div_nonneg (sub_nonneg.2 (min_le_right _ _)) hs.le
    · rw [zero_add, sieveIter_one, sieveIter_one]
      exact div_le_div₀ (sub_nonneg.2 (min_le_right _ _))
        (sub_le_sub_left (min_le_min hab le_rfl) 3) ha hab
    · rw [pow_zero, mul_one]
      exact sieveIter_one_le ((one_le_iterDom _).trans hs)
  | succ n ih =>
    obtain ⟨hcont, hnn, -, hle⟩ := ih
    set c := iterCut (n + 2) with hc
    set C := 2 * exp 2 * weightConst ^ n with hC
    have hC0 : 0 ≤ C := by
      have := weightConst_pos
      positivity
    have hc2 : 2 ≤ c := two_le_iterCut _
    have hcd : c = iterDom (n + 1) + 1 := iterCut_succ (n + 1)
    set g : ℝ → ℝ := fun t => sieveIter (n + 1) (t - 1) with hg
    have hg0 : ∀ t ∈ Ioi c, 0 ≤ g t := fun t ht => hnn _ (by linarith [mem_Ioi.1 ht])
    have hgb : ∀ t ∈ Ioi c, g t ≤ C * weight (t - 1) := fun t ht =>
      hle _ (by linarith [mem_Ioi.1 ht])
    have hgc : ContinuousOn g (Ioi c) :=
      hcont.comp (continuous_sub_right 1).continuousOn fun t ht =>
        mem_Ioi.2 (by linarith [mem_Ioi.1 ht])
    have hgi : IntegrableOn g (Ioi c) :=
      Integrable.mono' ((integrableOn_weight_sub 1 c).const_mul C)
        (hgc.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
          rw [norm_eq_abs, abs_of_nonneg (hg0 t ht)]
          exact hgb t ht)
    have hI0 : ∀ x, c ≤ x → 0 ≤ ∫ t in Ioi x, g t := fun x hx =>
      setIntegral_nonneg measurableSet_Ioi fun t ht => hg0 t (hx.trans_lt ht)
    have hform : sieveIter (n + 1 + 1) = fun s => (∫ t in Ioi (max s c), g t) / s :=
      funext (sieveIter_add_two n)
    refine ⟨?_, fun s hs => ?_, fun a ha b _ hab => ?_, fun s hs => ?_⟩
    · rw [hform]
      exact (continuous_integral_Ioi_max hgi).continuousOn.div continuousOn_id
        fun s hs => ne_of_gt hs
    · rw [hform]
      exact div_nonneg (hI0 _ (le_max_right _ _)) hs.le
    · rw [hform]
      refine div_le_div₀ (hI0 _ (le_max_right _ _)) ?_ ha hab
      exact setIntegral_mono_set (hgi.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          hg0 t ((le_max_right a c).trans_lt ht))
        (Eventually.of_forall (Ioi_subset_Ioi (max_le_max hab le_rfl)))
    · have hs0 : 0 < s := by linarith [one_le_iterDom (n + 1 + 1)]
      have h1 : ∫ t in Ioi (max s c), g t ≤ C * weightTail (max s c) := by
        rw [weightTail, ← MeasureTheory.integral_const_mul]
        exact setIntegral_mono_on (hgi.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
          ((integrableOn_weight_sub 1 _).const_mul C) measurableSet_Ioi
          fun t ht => hgb t ((le_max_right s c).trans_lt ht)
      have h2 := mul_le_mul_of_nonneg_left (weightTail_max_le hs) hC0
      rw [hform, div_le_iff₀ hs0, pow_succ]
      calc ∫ t in Ioi (max s c), g t ≤ C * weightTail (max s c) := h1
        _ ≤ C * (weightConst * (s * weight s)) := h2
        _ = 2 * exp 2 * (weightConst ^ n * weightConst) * weight s * s := by
          rw [hC]
          ring

/-- For `1 ≤ n`, the function `f_n` is continuous on `(0, ∞)`. -/
theorem continuousOn_sieveIter {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (sieveIter n) (Ioi 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (sieveIter_succ_props m).1

/-- For `1 ≤ n`, the function `f_n` is nonnegative on `(0, ∞)`. -/
theorem sieveIter_nonneg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) : 0 ≤ sieveIter n s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (sieveIter_succ_props m).2.1 s hs

/-- For `1 ≤ n`, the function `f_n` is antitone on `(0, ∞)`. -/
theorem antitoneOn_sieveIter {n : ℕ} (hn : 1 ≤ n) : AntitoneOn (sieveIter n) (Ioi 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (sieveIter_succ_props m).2.2.1

/-- The bound for `f_n` with the weight `h` and the constant `α`:
`f_n s ≤ 2 * exp 2 * α ^ (n - 1) * h s`, for odd `n` and `1 ≤ s`, and for even `n ≥ 2` and
`2 ≤ s`. -/
theorem sieveIter_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : iterDom n ≤ s) :
    sieveIter n s ≤ 2 * exp 2 * weightConst ^ (n - 1) * weight s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (sieveIter_succ_props m).2.2.2 s hs

/-- For `1 ≤ n`, the function `f_n (t - 1)` is integrable on `(c, ∞)` when `c - 1` is in the
domain of `f_n`. -/
theorem integrableOn_sieveIter_sub_one {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : iterDom n + 1 ≤ c) :
    IntegrableOn (fun t => sieveIter n (t - 1)) (Ioi c) := by
  have h1 := one_le_iterDom n
  refine Integrable.mono' ((integrableOn_weight_sub 1 c).const_mul
      (2 * exp 2 * weightConst ^ (n - 1)))
    (((continuousOn_sieveIter hn).comp (continuous_sub_right 1).continuousOn fun t ht =>
      mem_Ioi.2 (by linarith [mem_Ioi.1 ht])).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  rw [norm_eq_abs, abs_of_nonneg (sieveIter_nonneg hn (by linarith [mem_Ioi.1 ht]))]
  exact sieveIter_le hn (by linarith [mem_Ioi.1 ht])

/-- The differential equation of `f_n` for `2 ≤ n`: `(s * f_n s)' = -f_(n-1) (s - 1)` to the
right of `iterCut n`. -/
theorem hasDerivAt_mul_sieveIter (n : ℕ) {s : ℝ} (hs : iterCut (n + 2) < s) :
    HasDerivAt (fun u => u * sieveIter (n + 2) u) (-sieveIter (n + 1) (s - 1)) s := by
  have h2 := two_le_iterCut (n + 2)
  have hgi := integrableOn_sieveIter_sub_one (n := n + 1) (by lia) (iterCut_succ (n + 1)).ge
  have hgc : ContinuousOn (fun t => sieveIter (n + 1) (t - 1)) (Ioi (iterCut (n + 2))) :=
    (continuousOn_sieveIter (by lia)).comp (continuous_sub_right 1).continuousOn fun t ht =>
      mem_Ioi.2 (by linarith [mem_Ioi.1 ht])
  refine (hasDerivAt_integral_Ioi hgi hgc hs).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact mul_sieveIter n (mem_Ioi.1 hu).le

end LeanSieve.LinearSieve
