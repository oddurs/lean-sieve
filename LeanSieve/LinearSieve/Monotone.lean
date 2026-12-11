/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.LinearSieve
public import LeanSieve.LinearSieve.Functions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linear sieve functions are monotone

Let `(F, f)` be a linear sieve pair, `Challenge.IsLinearSievePair F f`.

## Main results

* `adjoint_identity`: `s (s - 1) (F s - f s) = ∫ x in (s - 1)..s, x (F x - f x)` for `2 ≤ s`.
* `f_lt_F`: `f s < F s` for `0 < s`.
* `F_antitoneOn_Ioi`, `f_monotoneOn_Ioi`: `F` is antitone and `f` is monotone on `(0, ∞)`.
* `f_nonneg_of_pos`, `F_pos_of_pos`: `0 ≤ f s` and `0 < F s` for `0 < s`.

The bounds `f s ≤ 1 ≤ F s` are not in this file. They need the common limit of `F` and `f`
at infinity, and that limit needs the constant `exp γ`.

## Method

The function `Q = F - f` satisfies `(s Q s)' = -Q (s - 1)` for `2 < s`, `s ≠ 3`. The
polynomial `q s = s - 1` solves the adjoint equation. So
`s q s Q s - ∫ x in (s - 1)..s, q (x + 1) Q x` is constant, and its value at `s = 2` is zero.
This is the inner product method for a delay-differential equation, with the adjoint
function of the linear sieve. The proofs here do not follow a text that was read. At a first
zero `s₀` of `Q` the integral is positive, so `Q s₀` is positive. Then
`s F' s = f (s - 1) - F s` and `s f' s = F (s - 1) - f s` keep their signs: at a first
failure `s₀`, `f (s₀ - 1) ≤ f s₀ < F s₀ ≤ F (s₀ - 1)`.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Real Set Filter Topology intervalIntegral MeasureTheory

variable {F f : ℝ → ℝ}

/-- The function `G` is differentiable where `u ↦ u * G u` is, away from zero. -/
theorem hasDerivAt_of_mul {G : ℝ → ℝ} {g' s : ℝ} (hs : s ≠ 0)
    (h : HasDerivAt (fun u => u * G u) g' s) : HasDerivAt G ((g' - G s) / s) s := by
  have h1 := h.div (hasDerivAt_id s) hs
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    simp [mul_div_cancel_left₀ (G u) hu]
  · simp only [id]
    field_simp

/-- The function `u ↦ u * (F u - f u)` is interval integrable on the positive half-line. -/
theorem intervalIntegrable_mul_sub (h : Challenge.IsLinearSievePair F f) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun u => u * (F u - f u)) volume a b :=
  ((continuousOn_id.mul (h.1.sub h.2.1)).mono fun x (hx : x ∈ uIcc a b) =>
    mem_Ioi.2 (lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable

/-- The delay equation of `Q = F - f`: `(s Q s)' = -Q (s - 1)` for `2 < s`, `s ≠ 3`. -/
theorem hasDerivAt_mul_sub (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs2 : 2 < s)
    (hs3 : s ≠ 3) : HasDerivAt (fun u => u * (F u - f u)) (f (s - 1) - F (s - 1)) s := by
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
  refine (h1.sub (hf' s hs2)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp [mul_sub]

/-- The adjoint identity of `F - f`. The adjoint function is `s - 1`. -/
theorem adjoint_identity (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 2 ≤ s) :
    s * (s - 1) * (F s - f s) = ∫ x in (s - 1)..s, x * (F x - f x) := by
  have hφc : ContinuousOn (fun u => u * (F u - f u)) (Ioi 0) :=
    continuousOn_id.mul (h.1.sub h.2.1)
  set φ : ℝ → ℝ := fun u => u * (F u - f u) with hφ
  set Φ : ℝ → ℝ := fun t => ∫ x in (1 : ℝ)..t, φ x with hΦ
  have hΦd : ∀ t, 0 < t → HasDerivAt Φ (φ t) t := fun t ht =>
    integral_hasDerivAt_right (intervalIntegrable_mul_sub h one_pos ht)
      (hφc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hφc.continuousAt (Ioi_mem_nhds ht))
  set J : ℝ → ℝ := fun t => (t - 1) * φ t - (Φ t - Φ (t - 1)) with hJ
  have hJc : ContinuousOn J (Ici 2) := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht
    have c1 : ContinuousAt φ t := hφc.continuousAt (Ioi_mem_nhds (by linarith))
    have c2 : ContinuousAt Φ t := (hΦd t (by linarith)).continuousAt
    have c3 : ContinuousAt (fun t => Φ (t - 1)) t :=
      ((hΦd (t - 1) (by linarith)).comp_sub_const t 1).continuousAt
    exact (((continuousAt_id.sub continuousAt_const).mul c1).sub
      (c2.sub c3)).continuousWithinAt
  have hJd : ∀ t, 2 < t → t ≠ 3 → HasDerivAt J 0 t := by
    intro t ht ht3
    have d1 := ((hasDerivAt_id' t).sub_const 1).mul (hasDerivAt_mul_sub h ht ht3)
    have d2 := (hΦd t (by linarith)).sub ((hΦd (t - 1) (by linarith)).comp_sub_const t 1)
    have e : φ (t - 1) = (t - 1) * (F (t - 1) - f (t - 1)) := rfl
    refine (d1.sub d2).congr_deriv ?_
    rw [e]
    ring
  have hJ2 : J 2 = 0 := by
    have hc : ∫ x in (1 : ℝ)..2, φ x = ∫ _ in (1 : ℝ)..2, 2 * exp eulerMascheroniConstant := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      simp only [hφ]
      rw [h.2.2.1 x (by linarith [hx.1]) (by linarith [hx.2]),
        h.2.2.2.1 x (by linarith [hx.1]) hx.2]
      field_simp
      ring
    have e : J 2 = (2 - 1) * (2 * (F 2 - f 2)) -
        ((∫ x in (1 : ℝ)..2, φ x) - ∫ x in (1 : ℝ)..(2 - 1), φ x) := rfl
    rw [e, show (2 : ℝ) - 1 = 1 by norm_num, integral_same, hc, intervalIntegral.integral_const,
      h.2.2.1 2 two_pos (by norm_num), h.2.2.2.1 2 two_pos le_rfl, smul_eq_mul]
    ring
  have hJ3 : J 3 = 0 := by
    rw [← hJ2]
    exact eq_of_hasDerivAt_zero (by norm_num) (hJc.mono fun x hx => hx.1)
      fun x hx => hJd x hx.1 hx.2.ne
  have hJs : J s = 0 := by
    rcases le_total s 3 with hs3 | hs3
    · rw [← hJ2]
      exact eq_of_hasDerivAt_zero hs (hJc.mono fun x hx => hx.1)
        fun x hx => hJd x hx.1 (hx.2.trans_le hs3).ne
    · rw [← hJ3]
      exact eq_of_hasDerivAt_zero hs3 (hJc.mono fun x hx => (by norm_num : (2 : ℝ) ≤ 3).trans hx.1)
        fun x hx => hJd x (by linarith [hx.1]) hx.1.ne'
  have hsub : Φ s - Φ (s - 1) = ∫ x in (s - 1)..s, φ x :=
    integral_interval_sub_left (intervalIntegrable_mul_sub h one_pos (by linarith))
      (intervalIntegrable_mul_sub h one_pos (by linarith))
  have e : J s = (s - 1) * (s * (F s - f s)) - (Φ s - Φ (s - 1)) := rfl
  rw [← hsub]
  linarith

/-- The upper function is above the lower function. -/
theorem f_lt_F (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 0 < s) : f s < F s := by
  have hsmall : ∀ t, 0 < t → t ≤ 2 → f t < F t := fun t ht ht2 => by
    rw [h.2.2.2.1 t ht ht2, h.2.2.1 t ht (by linarith)]
    positivity
  by_contra hcon
  rw [not_lt] at hcon
  have hs2 : 2 ≤ s := by
    by_contra h2
    exact absurd (hsmall s hs (not_le.1 h2).le) (not_lt.2 hcon)
  set Z : Set ℝ := {t ∈ Icc 2 s | F t ≤ f t} with hZ
  have hZcl : IsClosed Z :=
    isClosed_Icc.isClosed_le (h.1.mono fun x hx => lt_of_lt_of_le two_pos hx.1)
      (h.2.1.mono fun x hx => lt_of_lt_of_le two_pos hx.1)
  have hZcomp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZcl fun t ht => ht.1
  have hmem : sInf Z ∈ Z := hZcomp.sInf_mem ⟨s, ⟨hs2, le_rfl⟩, hcon⟩
  set s₀ := sInf Z
  have hpos : ∀ t, 0 < t → t < s₀ → f t < F t := by
    intro t ht hts
    rcases le_or_gt t 2 with h2 | h2
    · exact hsmall t ht h2
    · by_contra hle
      exact absurd (csInf_le hZcomp.bddBelow ⟨⟨h2.le, hts.le.trans hmem.1.2⟩, not_lt.1 hle⟩)
        (not_le.2 hts)
  have hint : 0 < ∫ x in (s₀ - 1)..s₀, x * (F x - f x) :=
    intervalIntegral_pos_of_pos_on
      (intervalIntegrable_mul_sub h (by linarith [hmem.1.1]) (by linarith [hmem.1.1]))
      (fun x hx => mul_pos (by linarith [hx.1, hmem.1.1])
        (sub_pos.2 (hpos x (by linarith [hx.1, hmem.1.1]) hx.2))) (by linarith)
  rw [← adjoint_identity h hmem.1.1] at hint
  have h0 : 0 < s₀ * (s₀ - 1) := mul_pos (by linarith [hmem.1.1]) (by linarith [hmem.1.1])
  linarith [(pos_iff_pos_of_mul_pos hint).1 h0, hmem.2]

/-- If `s F' s` and `s f' s` have the correct signs on `[3, c)`, then `F` is antitone and
`f` is monotone on `(0, c]`. -/
theorem antitoneOn_monotoneOn_of_lt (h : Challenge.IsLinearSievePair F f) {c : ℝ}
    (hc : 3 ≤ c) (hlt : ∀ t ∈ Ico 3 c, f (t - 1) < F t ∧ f t < F (t - 1)) :
    AntitoneOn F (Ioc 0 c) ∧ MonotoneOn f (Ioc 0 c) := by
  obtain ⟨hFc, hfc, hF, hf, hF', hf'⟩ := h
  have hF3 : AntitoneOn F (Icc 3 c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 3 c)
      (hFc.mono fun x hx => lt_of_lt_of_le three_pos hx.1) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hasDerivAt_of_mul (by linarith [hx.1])
        (hF' x hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_of_mul (by linarith [hx.1]) (hF' x hx.1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hlt x ⟨hx.1.le, hx.2⟩).1])
        (by linarith [hx.1])
  have hf3 : MonotoneOn f (Icc 3 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 3 c)
      (hfc.mono fun x hx => lt_of_lt_of_le three_pos hx.1) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hasDerivAt_of_mul (by linarith [hx.1])
        (hf' x (by linarith [hx.1]))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_of_mul (by linarith [hx.1]) (hf' x (by linarith [hx.1]))).deriv]
      exact div_nonneg (by linarith [(hlt x ⟨hx.1.le, hx.2⟩).2]) (by linarith [hx.1])
  have hf0 : MonotoneOn f (Ioc 0 3) :=
    (f_monotoneOn hfc hF hf hf').mono fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  constructor
  · intro x hx y hy hxy
    rcases le_total y 3 with hy3 | hy3
    · exact F_antitoneOn hF ⟨hx.1, hxy.trans hy3⟩ ⟨hy.1, hy3⟩ hxy
    · rcases le_total x 3 with hx3 | hx3
      · exact (hF3 ⟨le_rfl, hc⟩ ⟨hy3, hy.2⟩ hy3).trans
          (F_antitoneOn hF ⟨hx.1, hx3⟩ ⟨three_pos, le_rfl⟩ hx3)
      · exact hF3 ⟨hx3, hx.2⟩ ⟨hy3, hy.2⟩ hxy
  · intro x hx y hy hxy
    rcases le_total y 3 with hy3 | hy3
    · exact hf0 ⟨hx.1, hxy.trans hy3⟩ ⟨hy.1, hy3⟩ hxy
    · rcases le_total x 3 with hx3 | hx3
      · exact (hf0 ⟨hx.1, hx3⟩ ⟨three_pos, le_rfl⟩ hx3).trans
          (hf3 ⟨le_rfl, hc⟩ ⟨hy3, hy.2⟩ hy3)
      · exact hf3 ⟨hx3, hx.2⟩ ⟨hy3, hy.2⟩ hxy

/-- The signs of `s F' s` and `s f' s`: `f (t - 1) < F t` and `f t < F (t - 1)` for
`3 ≤ t`. -/
theorem lt_of_three_le (h : Challenge.IsLinearSievePair F f) {t : ℝ} (ht : 3 ≤ t) :
    f (t - 1) < F t ∧ f t < F (t - 1) := by
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  have hF1 : ContinuousOn F (Icc 3 t) := h.1.mono fun x hx => lt_of_lt_of_le three_pos hx.1
  have hf1 : ContinuousOn f (Icc 3 t) := h.2.1.mono fun x hx => lt_of_lt_of_le three_pos hx.1
  have hsub : ContinuousOn (fun u : ℝ => u - 1) (Icc 3 t) :=
    continuousOn_id.sub continuousOn_const
  have hF2 : ContinuousOn (fun u => F (u - 1)) (Icc 3 t) :=
    h.1.comp hsub fun x hx => by
      have := hx.1
      exact mem_Ioi.2 (by linarith)
  have hf2 : ContinuousOn (fun u => f (u - 1)) (Icc 3 t) :=
    h.2.1.comp hsub fun x hx => by
      have := hx.1
      exact mem_Ioi.2 (by linarith)
  set Z : Set ℝ := {u ∈ Icc 3 t | F u ≤ f (u - 1)} ∪ {u ∈ Icc 3 t | F (u - 1) ≤ f u} with hZ
  have hZcl : IsClosed Z :=
    (isClosed_Icc.isClosed_le hF1 hf2).union (isClosed_Icc.isClosed_le hF2 hf1)
  have hZsub : Z ⊆ Icc 3 t := by
    rintro u (hu | hu)
    exacts [hu.1, hu.1]
  have hZcomp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZcl hZsub
  have hne : Z.Nonempty :=
    ⟨t, hcon.elim (fun h1 => Or.inl ⟨⟨ht, le_rfl⟩, h1⟩) fun h2 => Or.inr ⟨⟨ht, le_rfl⟩, h2⟩⟩
  have hmem : sInf Z ∈ Z := hZcomp.sInf_mem hne
  set s₀ := sInf Z
  have h3 : 3 ≤ s₀ := (hZsub hmem).1
  have hlt : ∀ u ∈ Ico 3 s₀, f (u - 1) < F u ∧ f u < F (u - 1) := by
    intro u hu
    by_contra hu'
    rw [not_and_or, not_lt, not_lt] at hu'
    have huZ : u ∈ Z := hu'.elim
      (fun h1 => Or.inl ⟨⟨hu.1, hu.2.le.trans (hZsub hmem).2⟩, h1⟩)
      fun h2 => Or.inr ⟨⟨hu.1, hu.2.le.trans (hZsub hmem).2⟩, h2⟩
    exact absurd (csInf_le hZcomp.bddBelow huZ) (not_le.2 hu.2)
  obtain ⟨hFa, hfm⟩ := antitoneOn_monotoneOn_of_lt h h3 hlt
  have hQ := f_lt_F h (s := s₀) (by linarith)
  have h1 : f (s₀ - 1) ≤ f s₀ :=
    hfm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h2 : F s₀ ≤ F (s₀ - 1) :=
    hFa ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rcases hmem with hm | hm
  · linarith [hm.2]
  · linarith [hm.2]

/-- The upper function is antitone on `(0, ∞)`. -/
theorem F_antitoneOn_Ioi (h : Challenge.IsLinearSievePair F f) : AntitoneOn F (Ioi 0) :=
  fun _ hx y hy hxy =>
    (antitoneOn_monotoneOn_of_lt h (le_max_right y 3) fun _ ht => lt_of_three_le h ht.1).1
      ⟨hx, hxy.trans (le_max_left y 3)⟩ ⟨hy, le_max_left y 3⟩ hxy

/-- The lower function is monotone on `(0, ∞)`. -/
theorem f_monotoneOn_Ioi (h : Challenge.IsLinearSievePair F f) : MonotoneOn f (Ioi 0) :=
  fun _ hx y hy hxy =>
    (antitoneOn_monotoneOn_of_lt h (le_max_right y 3) fun _ ht => lt_of_three_le h ht.1).2
      ⟨hx, hxy.trans (le_max_left y 3)⟩ ⟨hy, le_max_left y 3⟩ hxy

/-- The lower function is nonnegative on `(0, ∞)`. -/
theorem f_nonneg_of_pos (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 0 < s) :
    0 ≤ f s := by
  have h2 := f_monotoneOn_Ioi h (mem_Ioi.2 (lt_min hs two_pos)) (mem_Ioi.2 hs) (min_le_left s 2)
  rwa [h.2.2.2.1 _ (lt_min hs two_pos) (min_le_right s 2)] at h2

/-- The upper function is positive on `(0, ∞)`. -/
theorem F_pos_of_pos (h : Challenge.IsLinearSievePair F f) {s : ℝ} (hs : 0 < s) : 0 < F s :=
  (f_nonneg_of_pos h hs).trans_lt (f_lt_F h hs)

end LeanSieve.LinearSieve
