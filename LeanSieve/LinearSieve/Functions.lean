/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The linear sieve functions

The linear sieve functions `F` and `f` are the continuous solutions on `(0, ∞)` of the
delay-differential system

* `F s = 2 * exp γ / s` for `0 < s ≤ 3`,
* `f s = 0` for `0 < s ≤ 2`,
* `(s * F s)' = f (s - 1)` for `3 < s`,
* `(s * f s)' = F (s - 1)` for `2 < s`.

Here `γ` is `Real.eulerMascheroniConstant`. Each theorem takes the conditions that it needs
as explicit hypotheses with the names `hFc`, `hfc`, `hF`, `hf`, `hF'` and `hf'`.

## Main results

* `f_eq`: `f s = 2 * exp γ * log (s - 1) / s` for `2 ≤ s ≤ 4`.
* `f_four`: `f 4 = exp γ * log 3 / 2`.
* `f_nonneg`, `f_monotoneOn`: `f` is nonnegative and monotone on `(0, 4]`.
* `F_pos`, `F_antitoneOn`: `F` is positive and antitone on `(0, 3]`.
* `exists_pair`: a pair `(F, f)` satisfies all six conditions.
* `pair_unique`: two pairs that satisfy the six conditions agree on `(0, ∞)`.

## Method

The proofs use the method of steps. The values on `(0, c]` determine the derivative on
`(c, c + 1]`. This is the classical argument for the system; see Friedlander and Iwaniec,
*Opera de Cribro*, Chapter 11, and Iwaniec, *On the error term in the linear sieve*,
Acta Arith. 19 (1971), §3. The existence proof iterates the integral form of the system.
The `n`-th iterate is correct on `(0, n + 2]`.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology intervalIntegral

/-- A function with derivative zero inside an interval takes equal values at the endpoints. -/
theorem eq_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Ioo a b, HasDerivAt g 0 x) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨c, -, h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hg hg'
  exact sub_eq_zero.1 ((div_eq_zero_iff.1 h.symm).resolve_right (sub_ne_zero.2 hlt.ne'))

section Facts

variable {F f : ℝ → ℝ}

/-- The explicit form of `s * f s` on `[2, 4]`. -/
theorem mul_f_eq (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s)
    {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * f s = 2 * exp eulerMascheroniConstant * log (s - 1) := by
  set A := 2 * exp eulerMascheroniConstant
  have key := eq_of_hasDerivAt_zero (g := fun u => u * f u - A * log (u - 1)) hs2 ?_ ?_
  · simp only [hf 2 two_pos le_rfl] at key
    norm_num at key
    linarith
  · refine (continuousOn_id.mul (hfc.mono fun x hx => ?_)).sub (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).log fun x hx => ?_))
    · exact lt_of_lt_of_le two_pos hx.1
    · have := hx.1
      exact ne_of_gt (by simpa using (by linarith : 0 < x - 1))
  · intro x hx
    have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
    have h1 := hf' x hx.1
    rw [hF (x - 1) (by linarith [hx.1]) (by linarith [hx.2])] at h1
    have h2 : HasDerivAt (fun u => A * log (u - 1)) (A / (x - 1)) x := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id x).sub_const 1).log hx1).const_mul A
    have h := h1.sub h2
    rwa [sub_self] at h

/-- The explicit form of `f` on `[2, 4]`. -/
theorem f_eq (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s)
    {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f s = 2 * exp eulerMascheroniConstant * log (s - 1) / s := by
  rw [eq_div_iff (by linarith), mul_comm]
  exact mul_f_eq hfc hF hf hf' hs2 hs4

/-- The value of `f` at 4. -/
theorem f_four (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    f 4 = exp eulerMascheroniConstant * log 3 / 2 := by
  rw [f_eq hfc hF hf hf' (by norm_num) le_rfl]
  norm_num
  ring

/-- The function `f` is nonnegative on `(0, 4]`. -/
theorem f_nonneg (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s)
    {s : ℝ} (hs0 : 0 < s) (hs4 : s ≤ 4) : 0 ≤ f s := by
  rcases le_total s 2 with hs2 | hs2
  · exact (hf s hs0 hs2).ge
  · rw [f_eq hfc hF hf hf' hs2 hs4]
    have := log_nonneg (by linarith : 1 ≤ s - 1)
    positivity

/-- The function `s ↦ log (s - 1) / s` is monotone on `[2, 4]`. -/
theorem log_sub_one_div_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    log (a - 1) / a ≤ log (b - 1) / b := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  -- The chord bound for the logarithm between `a - 1` and `b - 1`.
  have h1 : log (a - 1) + (b - a) / (b - 1) ≤ log (b - 1) := by
    have h := one_sub_inv_le_log_of_pos (div_pos hb1 ha1)
    rw [log_div hb1.ne' ha1.ne', inv_div] at h
    have : 1 - (a - 1) / (b - 1) = (b - a) / (b - 1) := by field_simp; ring
    linarith
  -- The tangent bound at 2 gives `log (a - 1) ≤ a / 3` on `[2, 4]`.
  have h2 : log (a - 1) ≤ a / 3 := by
    have h := log_le_sub_one_of_pos (div_pos ha1 two_pos)
    rw [log_div ha1.ne' two_ne_zero] at h
    linarith [log_two_lt_d9]
  have h3 : a / 3 ≤ a / (b - 1) := div_le_div_of_nonneg_left ha0.le hb1 (by linarith)
  have h4 : (b - a) / (b - 1) * a = (b - a) * (a / (b - 1)) := by ring
  rw [div_le_div_iff₀ ha0 (by linarith)]
  linarith [mul_le_mul_of_nonneg_right h1 ha0.le,
    mul_le_mul_of_nonneg_right (h2.trans h3) (sub_nonneg.2 hab)]

/-- The function `f` is monotone on `(0, 4]`. -/
theorem f_monotoneOn (hfc : ContinuousOn f (Ioi 0))
    (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    (hf : ∀ s, 0 < s → s ≤ 2 → f s = 0)
    (hf' : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) :
    MonotoneOn f (Ioc 0 4) := by
  intro a ha b hb hab
  rcases le_total a 2 with ha2 | ha2
  · rw [hf a ha.1 ha2]
    exact f_nonneg hfc hF hf hf' hb.1 hb.2
  · rw [f_eq hfc hF hf hf' ha2 ha.2, f_eq hfc hF hf hf' (ha2.trans hab) hb.2,
      mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (log_sub_one_div_le ha2 hab hb.2) (by positivity)

/-- The function `F` is positive on `(0, 3]`. -/
theorem F_pos (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s)
    {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : 0 < F s := by
  rw [hF s hs0 hs3]
  positivity

/-- The function `F` is antitone on `(0, 3]`. -/
theorem F_antitoneOn (hF : ∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s) :
    AntitoneOn F (Ioc 0 3) := by
  intro a ha b hb hab
  rw [hF a ha.1 ha.2, hF b hb.1 hb.2]
  exact div_le_div_of_nonneg_left (by positivity) ha.1 hab

end Facts

/-! ### Uniqueness -/

/-- Two pairs that satisfy the six conditions agree on `(0, ∞)`. -/
theorem pair_unique {F₁ f₁ F₂ f₂ : ℝ → ℝ}
    (hFc₁ : ContinuousOn F₁ (Ioi 0)) (hfc₁ : ContinuousOn f₁ (Ioi 0))
    (hF₁ : ∀ s, 0 < s → s ≤ 3 → F₁ s = 2 * exp eulerMascheroniConstant / s)
    (hf₁ : ∀ s, 0 < s → s ≤ 2 → f₁ s = 0)
    (hF'₁ : ∀ s, 3 < s → HasDerivAt (fun u => u * F₁ u) (f₁ (s - 1)) s)
    (hf'₁ : ∀ s, 2 < s → HasDerivAt (fun u => u * f₁ u) (F₁ (s - 1)) s)
    (hFc₂ : ContinuousOn F₂ (Ioi 0)) (hfc₂ : ContinuousOn f₂ (Ioi 0))
    (hF₂ : ∀ s, 0 < s → s ≤ 3 → F₂ s = 2 * exp eulerMascheroniConstant / s)
    (hf₂ : ∀ s, 0 < s → s ≤ 2 → f₂ s = 0)
    (hF'₂ : ∀ s, 3 < s → HasDerivAt (fun u => u * F₂ u) (f₂ (s - 1)) s)
    (hf'₂ : ∀ s, 2 < s → HasDerivAt (fun u => u * f₂ u) (F₂ (s - 1)) s)
    {s : ℝ} (hs : 0 < s) : F₁ s = F₂ s ∧ f₁ s = f₂ s := by
  -- The pairs agree on `(0, n + 2]` for each `n`.
  have step : ∀ n : ℕ, ∀ s : ℝ, 0 < s → s ≤ n + 2 → F₁ s = F₂ s ∧ f₁ s = f₂ s := by
    intro n
    induction n with
    | zero =>
      intro s hs0 hs2
      have hs2' : s ≤ 2 := by simpa using hs2
      exact ⟨by rw [hF₁ s hs0 (by linarith), hF₂ s hs0 (by linarith)],
        by rw [hf₁ s hs0 hs2', hf₂ s hs0 hs2']⟩
    | succ n ih =>
      intro s hs0 hsn
      push_cast at hsn
      -- The difference of the two products has derivative zero on `(c, s)`.
      have diff : ∀ (G₁ G₂ g₁ g₂ : ℝ → ℝ) (c : ℝ), 0 < c →
          ContinuousOn G₁ (Ioi 0) → ContinuousOn G₂ (Ioi 0) →
          (∀ x, c < x → HasDerivAt (fun u => u * G₁ u) (g₁ (x - 1)) x) →
          (∀ x, c < x → HasDerivAt (fun u => u * G₂ u) (g₂ (x - 1)) x) →
          (∀ x : ℝ, 0 < x → x ≤ n + 2 → g₁ x = g₂ x) → 1 ≤ c →
          G₁ c = G₂ c → c ≤ s → G₁ s = G₂ s := by
        intro G₁ G₂ g₁ g₂ c hc0 hc₁ hc₂ hd₁ hd₂ hg hc1 hGc hcs
        have key := eq_of_hasDerivAt_zero (g := fun u => u * G₁ u - u * G₂ u) hcs ?_ ?_
        · simp only [hGc, sub_self, sub_eq_zero] at key
          exact mul_left_cancel₀ hs0.ne' key
        · have hsub : Icc c s ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hc0 hx.1
          exact (continuousOn_id.mul (hc₁.mono hsub)).sub (continuousOn_id.mul (hc₂.mono hsub))
        · intro x hx
          have h := (hd₁ x hx.1).sub (hd₂ x hx.1)
          rwa [hg (x - 1) (by linarith [hx.1]) (by linarith [hx.2]), sub_self] at h
      constructor
      · rcases le_total s 3 with hs3 | hs3
        · rw [hF₁ s hs0 hs3, hF₂ s hs0 hs3]
        · exact diff F₁ F₂ f₁ f₂ 3 three_pos hFc₁ hFc₂ hF'₁ hF'₂ (fun x h0 hx => (ih x h0 hx).2)
            (by norm_num) (by rw [hF₁ 3 three_pos le_rfl, hF₂ 3 three_pos le_rfl]) hs3
      · rcases le_total s 2 with hs2 | hs2
        · rw [hf₁ s hs0 hs2, hf₂ s hs0 hs2]
        · exact diff f₁ f₂ F₁ F₂ 2 two_pos hfc₁ hfc₂ hf'₁ hf'₂ (fun x h0 hx => (ih x h0 hx).1)
            (by norm_num) (by rw [hf₁ 2 two_pos le_rfl, hf₂ 2 two_pos le_rfl]) hs2
  exact step ⌈s⌉₊ s hs (by linarith [Nat.le_ceil s])

/-! ### Existence -/

/-- The integrand of the integral form of the system. The maximum with 1 makes the kernel
continuous on the whole line. The integrals use the kernel only where `2 ≤ t`. -/
noncomputable def shiftKernel (h : ℝ → ℝ) (t : ℝ) : ℝ := h (t - 1) / max (t - 1) 1

theorem shiftKernel_of_two_le (h : ℝ → ℝ) {t : ℝ} (ht : 2 ≤ t) :
    shiftKernel h t = h (t - 1) / (t - 1) := by
  rw [shiftKernel, max_eq_left (by linarith)]

theorem continuous_shiftKernel {h : ℝ → ℝ} (hh : Continuous h) : Continuous (shiftKernel h) :=
  (hh.comp (continuous_sub_right 1)).div ((continuous_sub_right 1).max continuous_const)
    fun _ => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- The iterates of the integral form of the system. The first component approximates
`s * F s` and the second component approximates `s * f s`. -/
noncomputable def stepPair : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 2 * exp eulerMascheroniConstant, fun _ => 0)
  | n + 1 =>
    (fun s => 2 * exp eulerMascheroniConstant + ∫ t in 3..max s 3, shiftKernel (stepPair n).2 t,
      fun s => ∫ t in 2..max s 2, shiftKernel (stepPair n).1 t)

theorem continuous_stepPair (n : ℕ) : Continuous (stepPair n).1 ∧ Continuous (stepPair n).2 := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    have h1 := continuous_shiftKernel ih.1
    have h2 := continuous_shiftKernel ih.2
    exact ⟨continuous_const.add ((continuous_primitive (fun _ _ => h2.intervalIntegrable _ _)
        3).comp (continuous_id.max continuous_const)),
      (continuous_primitive (fun _ _ => h1.intervalIntegrable _ _) 2).comp
        (continuous_id.max continuous_const)⟩

/-- Consecutive iterates agree on `(-∞, n + 2]`. -/
theorem stepPair_succ_eq (n : ℕ) : ∀ s : ℝ, s ≤ n + 2 →
    (stepPair (n + 1)).1 s = (stepPair n).1 s ∧ (stepPair (n + 1)).2 s = (stepPair n).2 s := by
  induction n with
  | zero =>
    intro s hs
    have hs2 : s ≤ 2 := by simpa using hs
    simp [stepPair, max_eq_right hs2, max_eq_right (hs2.trans (by norm_num : (2 : ℝ) ≤ 3))]
  | succ n ih =>
    intro s hs
    push_cast at hs
    have hn := n.cast_nonneg (α := ℝ)
    constructor
    · change _ + ∫ t in 3..max s 3, shiftKernel (stepPair (n + 1)).2 t =
        _ + ∫ t in 3..max s 3, shiftKernel (stepPair n).2 t
      congr 1
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (le_max_right _ _)] at ht
      have : t - 1 ≤ n + 2 := by linarith [ht.2, max_le hs (by linarith : (3 : ℝ) ≤ n + 1 + 2)]
      simp only [shiftKernel, (ih _ this).2]
    · change ∫ t in 2..max s 2, shiftKernel (stepPair (n + 1)).1 t =
        ∫ t in 2..max s 2, shiftKernel (stepPair n).1 t
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (le_max_right _ _)] at ht
      have : t - 1 ≤ n + 2 := by linarith [ht.2, max_le hs (by linarith : (2 : ℝ) ≤ n + 1 + 2)]
      simp only [shiftKernel, (ih _ this).1]

/-- The iterates are stationary on `(-∞, n + 2]` from the index `n`. -/
theorem stepPair_eq_of_le {m n : ℕ} (hnm : n ≤ m) {s : ℝ} (hs : s ≤ n + 2) :
    (stepPair m).1 s = (stepPair n).1 s ∧ (stepPair m).2 s = (stepPair n).2 s := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m hnm ih =>
    have hm : s ≤ m + 2 := hs.trans (by gcongr)
    exact ⟨(stepPair_succ_eq m s hm).1.trans ih.1, (stepPair_succ_eq m s hm).2.trans ih.2⟩

/-- The limit of the first components of the iterates. Its value at `s` is `s * F s`. -/
noncomputable def limitP (s : ℝ) : ℝ := (stepPair ⌈s⌉₊).1 s

/-- The limit of the second components of the iterates. Its value at `s` is `s * f s`. -/
noncomputable def limitQ (s : ℝ) : ℝ := (stepPair ⌈s⌉₊).2 s

theorem limit_eq_stepPair (m : ℕ) {s : ℝ} (hs : s ≤ m + 2) :
    limitP s = (stepPair m).1 s ∧ limitQ s = (stepPair m).2 s := by
  have hc : s ≤ (⌈s⌉₊ : ℝ) + 2 := by linarith [Nat.le_ceil s]
  rcases le_total m ⌈s⌉₊ with h | h
  · exact stepPair_eq_of_le h hs
  · exact ⟨(stepPair_eq_of_le h hc).1.symm, (stepPair_eq_of_le h hc).2.symm⟩

/-- Near each point the limits agree with one iterate. -/
theorem limit_eventuallyEq (m : ℕ) {s : ℝ} (hs : s < m + 2) :
    limitP =ᶠ[𝓝 s] (stepPair m).1 ∧ limitQ =ᶠ[𝓝 s] (stepPair m).2 :=
  ⟨eventually_of_mem (Iio_mem_nhds hs) fun _ hu => (limit_eq_stepPair m (le_of_lt hu)).1,
    eventually_of_mem (Iio_mem_nhds hs) fun _ hu => (limit_eq_stepPair m (le_of_lt hu)).2⟩

theorem continuous_limitP : Continuous limitP :=
  continuous_iff_continuousAt.2 fun s =>
    (continuous_stepPair ⌈s⌉₊).1.continuousAt.congr
      (limit_eventuallyEq ⌈s⌉₊ (by linarith [Nat.le_ceil s])).1.symm

theorem continuous_limitQ : Continuous limitQ :=
  continuous_iff_continuousAt.2 fun s =>
    (continuous_stepPair ⌈s⌉₊).2.continuousAt.congr
      (limit_eventuallyEq ⌈s⌉₊ (by linarith [Nat.le_ceil s])).2.symm

theorem limitP_of_le_three {s : ℝ} (hs : s ≤ 3) : limitP s = 2 * exp eulerMascheroniConstant := by
  rw [(limit_eq_stepPair 1 (by norm_num; linarith)).1]
  simp [stepPair, max_eq_right hs]

theorem limitQ_of_le_two {s : ℝ} (hs : s ≤ 2) : limitQ s = 0 := by
  rw [(limit_eq_stepPair 0 (by simpa using hs)).2]
  rfl

theorem hasDerivAt_limitP {s : ℝ} (hs : 3 < s) :
    HasDerivAt limitP (limitQ (s - 1) / (s - 1)) s := by
  set m := ⌈s⌉₊
  have hm : s ≤ m := Nat.le_ceil s
  have hk := continuous_shiftKernel (continuous_stepPair m).2
  have h1 : HasDerivAt (fun u => 2 * exp eulerMascheroniConstant +
      ∫ t in 3..u, shiftKernel (stepPair m).2 t) (shiftKernel (stepPair m).2 s) s :=
    (hk.integral_hasStrictDerivAt 3 s).hasDerivAt.const_add _
  rw [shiftKernel_of_two_le _ (by linarith),
    ← (limit_eq_stepPair m (by linarith : s - 1 ≤ m + 2)).2] at h1
  refine h1.congr_of_eventuallyEq
    ((limit_eventuallyEq (m + 1) (by push_cast; linarith)).1.trans ?_)
  filter_upwards [Ioi_mem_nhds hs] with u hu
  simp [stepPair, max_eq_left (le_of_lt hu)]

theorem hasDerivAt_limitQ {s : ℝ} (hs : 2 < s) :
    HasDerivAt limitQ (limitP (s - 1) / (s - 1)) s := by
  set m := ⌈s⌉₊
  have hm : s ≤ m := Nat.le_ceil s
  have hk := continuous_shiftKernel (continuous_stepPair m).1
  have h1 : HasDerivAt (fun u => ∫ t in 2..u, shiftKernel (stepPair m).1 t)
      (shiftKernel (stepPair m).1 s) s :=
    (hk.integral_hasStrictDerivAt 2 s).hasDerivAt
  rw [shiftKernel_of_two_le _ hs.le,
    ← (limit_eq_stepPair m (by linarith : s - 1 ≤ m + 2)).1] at h1
  refine h1.congr_of_eventuallyEq
    ((limit_eventuallyEq (m + 1) (by push_cast; linarith)).2.trans ?_)
  filter_upwards [Ioi_mem_nhds hs] with u hu
  simp [stepPair, max_eq_left (le_of_lt hu)]

/-- A pair `(F, f)` satisfies the six conditions. The conditions are therefore consistent. -/
theorem exists_pair : ∃ F f : ℝ → ℝ,
    ContinuousOn F (Ioi 0) ∧ ContinuousOn f (Ioi 0) ∧
    (∀ s, 0 < s → s ≤ 3 → F s = 2 * exp eulerMascheroniConstant / s) ∧
    (∀ s, 0 < s → s ≤ 2 → f s = 0) ∧
    (∀ s, 3 < s → HasDerivAt (fun u => u * F u) (f (s - 1)) s) ∧
    (∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s) := by
  -- Near a positive point the product `u * (P u / u)` is `P u`.
  have cancel : ∀ (P : ℝ → ℝ) {s : ℝ}, 0 < s → (fun u => u * (P u / u)) =ᶠ[𝓝 s] P :=
    fun P s hs => eventually_of_mem (Ioi_mem_nhds hs) fun u hu => mul_div_cancel₀ _ (ne_of_gt hu)
  refine ⟨fun s => limitP s / s, fun s => limitQ s / s,
    continuous_limitP.continuousOn.div continuousOn_id fun s hs => ne_of_gt hs,
    continuous_limitQ.continuousOn.div continuousOn_id fun s hs => ne_of_gt hs,
    fun s _ hs3 => by simp [limitP_of_le_three hs3], fun s _ hs2 => by simp [limitQ_of_le_two hs2],
    fun s hs => (hasDerivAt_limitP hs).congr_of_eventuallyEq (cancel _ (by linarith)),
    fun s hs => (hasDerivAt_limitQ hs).congr_of_eventuallyEq (cancel _ (by linarith))⟩

end LeanSieve.LinearSieve
