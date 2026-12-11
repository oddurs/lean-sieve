/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Partial summation over the sifting primes, with a bound on one side

Let `S` be a finite set of numbers in `[a, z)` and let `V u` be the product of `1 - g q` over
the `q ∈ S` below `u`. The sums of this file are `∑ p ∈ S, g p * V p * φ p` for a monotone
nonnegative `φ`.

## Main results

* `sum_mul_prod_mul_le_of_le`: let `V u ≤ W u` on `[a, z]`, where `W u - W v` is the integral
  of a nonnegative continuous `w` over `[u, v]`. Then the sum is at most
  `(W z - V z) * φ z + ∫ u in a..z, φ u * w u`.
* `sum_mul_prod_mul_le_log`: let `1 < a` and `V u ≤ K * V z * (log z / log u)` on `[a, z]`.
  Then the sum is at most
  `V z * ((K - 1) * φ z + K * ∫ u in a..z, φ u * (log z / (u * (log u) ^ 2)))`.
* `sum_mul_prod_mul_comp_le`: the second result for `φ u = Φ (log D / log u - 1)` with a
  continuous antitone nonnegative `Φ`. With `s = log D / log z`, the bound is
  `V z * ((K - 1) * Φ (s - 1) + K / s * ∫ t in s..(log D / log a), Φ (t - 1))`.

The bound on `V` is an upper bound only. The proof needs no lower bound for `V` and no
bound for the sum of `g p`.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452, Section 2.4, uses the second result in the proof of
its lemma on `T_n (D, z)`. That text takes the result from Lemma 9.8 of M. B. Nathanson,
*Additive Number Theory: The Classical Bases*. This project did not read that book.
M. Bordignon, arXiv:2007.08774, Section 3, states that lemma without a proof: for a
continuous increasing `Φ` on `[w, z]`, the sum of `g p * V p * Φ p` over `w ≤ p < z` is at
most `(K - 1) V z Φ z - K V z ∫ Φ u d (log z / log u)`. The second result is that statement
for a monotone nonnegative `φ`, and `φ` need not be continuous. In that statement `V` has
the primes below `w` also. The bound on `V u / V z` does not change when the primes below
`w` leave `V`, so the second result gives that statement.

The proof here was written for this project. It is an induction on the largest member `t` of
`S`. The step from `z` to `t` uses `g t * V t = V t - V z`, the bound
`φ t * (W t - W z) ≤ ∫ u in t..z, φ u * w u` and the sign of `(W z - V z) * (φ z - φ t)`.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Finset

/-- Partial summation with a majorant `W` of the partial products. The difference
`W u - W v` is the integral of `w` over `[u, v]`. -/
theorem sum_mul_prod_mul_le_of_le {S : Finset ℕ} {g : ℕ → ℝ} {a z : ℝ} {φ w W : ℝ → ℝ}
    (haz : a ≤ z) (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < z)
    (hφ : MonotoneOn φ (Set.Icc a z)) (hφ0 : ∀ u ∈ Set.Icc a z, 0 ≤ φ u)
    (hw : ContinuousOn w (Set.Icc a z)) (hw0 : ∀ u ∈ Set.Icc a z, 0 ≤ w u)
    (hW : ∀ u v, a ≤ u → u ≤ v → v ≤ z → W u - W v = ∫ t in u..v, w t)
    (hV : ∀ u ∈ Set.Icc a z, ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤ W u) :
    ∑ p ∈ S, g p * (∏ q ∈ S with q < p, (1 - g q)) * φ p ≤
      (W z - ∏ q ∈ S, (1 - g q)) * φ z + ∫ u in a..z, φ u * w u := by
  induction S using Finset.induction_on_max generalizing z with
  | empty =>
    have h1 := hV z ⟨haz, le_rfl⟩
    rw [filter_empty, prod_empty] at h1
    have h2 : 0 ≤ ∫ u in a..z, φ u * w u :=
      intervalIntegral.integral_nonneg haz fun u hu => mul_nonneg (hφ0 u hu) (hw0 u hu)
    have h3 := mul_nonneg (sub_nonneg.2 h1) (hφ0 z ⟨haz, le_rfl⟩)
    rw [sum_empty, prod_empty]
    linarith
  | insert t T hlt ih =>
    have htn : t ∉ T := fun h => lt_irrefl t (hlt t h)
    obtain ⟨hta, htz⟩ := hS t (mem_insert_self _ _)
    have hsub : Set.Icc a (t : ℝ) ⊆ Set.Icc a z := Set.Icc_subset_Icc le_rfl htz.le
    have hsub' : Set.Icc (t : ℝ) z ⊆ Set.Icc a z := Set.Icc_subset_Icc hta le_rfl
    have h1 : (insert t T).filter (· < t) = T := by
      simp [filter_insert, filter_true_of_mem hlt]
    have h2 : ∀ p ∈ T, (insert t T).filter (· < p) = T.filter (· < p) := fun p hp => by
      simp [filter_insert, (hlt p hp).not_gt]
    have h3 : ∑ p ∈ T, g p * (∏ q ∈ insert t T with q < p, (1 - g q)) * φ p =
        ∑ p ∈ T, g p * (∏ q ∈ T with q < p, (1 - g q)) * φ p :=
      sum_congr rfl fun p hp => by rw [h2 p hp]
    have hih := ih (z := (t : ℝ)) hta
      (fun p hp => ⟨(hS p (mem_insert_of_mem hp)).1, Nat.cast_lt.2 (hlt p hp)⟩)
      (hφ.mono hsub) (fun u hu => hφ0 u (hsub hu)) (hw.mono hsub) (fun u hu => hw0 u (hsub hu))
      (fun u v hu huv hv => hW u v hu huv (hv.trans htz.le))
      (fun u hu => by
        have h := hV u (hsub hu)
        have hf : (insert t T).filter (fun q : ℕ => (q : ℝ) < u) =
            T.filter (fun q : ℕ => (q : ℝ) < u) := by simp [filter_insert, not_lt.2 hu.2]
        rwa [hf] at h)
    have hVz := hV z ⟨haz, le_rfl⟩
    rw [filter_true_of_mem fun q hq => (hS q hq).2, prod_insert htn] at hVz
    have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ z →
        IntervalIntegrable (fun x => φ x * w x) MeasureTheory.volume u v := by
      intro u v hu huv hv
      have hs : Set.uIcc u v ⊆ Set.Icc a z := by
        rw [Set.uIcc_of_le huv]
        exact Set.Icc_subset_Icc hu hv
      exact (hφ.mono hs).intervalIntegrable.mul_continuousOn (hw.mono hs)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint a t le_rfl hta htz.le) (hint t z hta htz.le le_rfl)
    have hkey1 : φ t * (W t - W z) ≤ ∫ u in (t : ℝ)..z, φ u * w u := by
      rw [hW t z hta htz.le le_rfl, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on htz.le ?_ (hint t z hta htz.le le_rfl) fun u hu =>
        mul_le_mul_of_nonneg_right (hφ ⟨hta, htz.le⟩ (hsub' hu) hu.1) (hw0 u (hsub' hu))
      exact ((hw.mono hsub').intervalIntegrable_of_Icc htz.le).const_mul _
    have hkey2 := mul_le_mul_of_nonneg_left (hφ ⟨hta, htz.le⟩ ⟨haz, le_rfl⟩ htz.le)
      (sub_nonneg.2 hVz)
    rw [sum_insert htn, h1, h3, prod_insert htn, ← hsplit]
    linarith

/-- Partial summation for a sieve of dimension 1. The hypothesis is the upper bound
`V u ≤ K * V z * (log z / log u)` for `a ≤ u ≤ z`. -/
theorem sum_mul_prod_mul_le_log {S : Finset ℕ} {g : ℕ → ℝ} {a z K : ℝ} {φ : ℝ → ℝ}
    (ha : 1 < a) (haz : a ≤ z) (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ S, g p ≤ 1)
    (hφ : MonotoneOn φ (Set.Icc a z)) (hφ0 : ∀ u ∈ Set.Icc a z, 0 ≤ φ u)
    (hV : ∀ u ∈ Set.Icc a z, ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
      K * (∏ q ∈ S, (1 - g q)) * (Real.log z / Real.log u)) :
    ∑ p ∈ S, g p * (∏ q ∈ S with q < p, (1 - g q)) * φ p ≤
      (∏ q ∈ S, (1 - g q)) * ((K - 1) * φ z +
        K * ∫ u in a..z, φ u * (Real.log z / (u * Real.log u ^ 2))) := by
  set V := ∏ q ∈ S, (1 - g q) with hVdef
  have hV0 : 0 ≤ V := prod_nonneg fun q hq => sub_nonneg.2 (hg q hq)
  have hlogz : 0 < Real.log z := Real.log_pos (ha.trans_le haz)
  have hVz := hV z ⟨haz, le_rfl⟩
  rw [filter_true_of_mem fun q hq => (hS q hq).2, div_self hlogz.ne', mul_one] at hVz
  have hc : 0 ≤ K * V * Real.log z := mul_nonneg (hV0.trans hVz) hlogz.le
  have hlog : ∀ u, a ≤ u → 0 < Real.log u := fun u hu => Real.log_pos (ha.trans_le hu)
  have hwc : ContinuousOn (fun u : ℝ => K * V * Real.log z / (u * Real.log u ^ 2))
      (Set.Ici a) := by
    refine continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_
    · exact fun u hu => (zero_lt_one.trans (ha.trans_le hu)).ne'
    · exact fun u hu => mul_ne_zero (zero_lt_one.trans (ha.trans_le hu)).ne'
        (pow_ne_zero 2 (hlog u hu).ne')
  have hmain := sum_mul_prod_mul_le_of_le (S := S) (g := g) (φ := φ)
    (w := fun u => K * V * Real.log z / (u * Real.log u ^ 2))
    (W := fun u => K * V * Real.log z / Real.log u) haz hS hφ hφ0
    (hwc.mono fun u hu => hu.1)
    (fun u hu => div_nonneg hc (mul_nonneg (zero_le_one.trans (ha.le.trans hu.1))
      (sq_nonneg _)))
    (fun u v hu huv _ => by
      have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t => -(K * V * Real.log z / Real.log t))
          (K * V * Real.log z / (x * Real.log x ^ 2)) x := by
        intro x hx
        rw [Set.uIcc_of_le huv] at hx
        have hx0 : 0 < x := zero_lt_one.trans (ha.trans_le (hu.trans hx.1))
        have hl := (hlog x (hu.trans hx.1)).ne'
        have h := (((Real.hasDerivAt_log hx0.ne').inv hl).const_mul (K * V * Real.log z)).neg
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · field_simp
      have hi : IntervalIntegrable (fun x => K * V * Real.log z / (x * Real.log x ^ 2))
          MeasureTheory.volume u v :=
        (hwc.mono fun x hx => by
          rw [Set.uIcc_of_le huv] at hx
          exact hu.trans hx.1).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
      ring)
    (fun u hu => by
      have h := hV u hu
      rwa [← mul_div_assoc] at h)
  have hint : ∫ u in a..z, φ u * (K * V * Real.log z / (u * Real.log u ^ 2)) =
      K * V * ∫ u in a..z, φ u * (Real.log z / (u * Real.log u ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hint, mul_div_assoc, div_self hlogz.ne', mul_one, ← hVdef] at hmain
  exact hmain.trans_eq (by ring)

/-- Partial summation for a sieve of dimension 1, for a function of `log D / log p - 1`.
With `s = log D / log z`, the integral is over `s ≤ t ≤ log D / log a`, and its factor
`log z / log D` is `1 / s`. -/
theorem sum_mul_prod_mul_comp_le {S : Finset ℕ} {g : ℕ → ℝ} {a z K D : ℝ} {Φ : ℝ → ℝ}
    (ha : 1 < a) (haz : a ≤ z) (hD : 1 < D) (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ S, g p ≤ 1)
    (hΦ : AntitoneOn Φ (Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1)))
    (hΦc : ContinuousOn Φ
      (Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1)))
    (hΦ0 : ∀ t ∈ Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1), 0 ≤ Φ t)
    (hV : ∀ u ∈ Set.Icc a z, ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
      K * (∏ q ∈ S, (1 - g q)) * (Real.log z / Real.log u)) :
    ∑ p ∈ S, g p * (∏ q ∈ S with q < p, (1 - g q)) * Φ (Real.log D / Real.log p - 1) ≤
      (∏ q ∈ S, (1 - g q)) * ((K - 1) * Φ (Real.log D / Real.log z - 1) +
        K * (Real.log z / Real.log D) *
          ∫ t in (Real.log D / Real.log z)..(Real.log D / Real.log a), Φ (t - 1)) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hlog : ∀ u, a ≤ u → 0 < Real.log u := fun u hu => Real.log_pos (ha.trans_le hu)
  have hpos : ∀ u, a ≤ u → 0 < u := fun u hu => zero_lt_one.trans (ha.trans_le hu)
  have hanti : ∀ u v, a ≤ u → u ≤ v →
      Real.log D / Real.log v ≤ Real.log D / Real.log u := fun u v hu huv =>
    div_le_div_of_nonneg_left hlogD.le (hlog u hu) (Real.log_le_log (hpos u hu) huv)
  have hmem : ∀ u ∈ Set.Icc a z, Real.log D / Real.log u - 1 ∈
      Set.Icc (Real.log D / Real.log z - 1) (Real.log D / Real.log a - 1) := fun u hu =>
    ⟨sub_le_sub_right (hanti u z hu.1 hu.2) 1, sub_le_sub_right (hanti a u le_rfl hu.1) 1⟩
  have hmain := sum_mul_prod_mul_le_log (φ := fun u => Φ (Real.log D / Real.log u - 1))
    ha haz hS hg
    (fun u hu v hv huv => hΦ (hmem v hv) (hmem u hu) (sub_le_sub_right (hanti u v hu.1 huv) 1))
    (fun u hu => hΦ0 _ (hmem u hu)) hV
  -- The substitution `t = log D / log u`.
  have hderiv : ∀ x ∈ Set.uIcc a z, HasDerivAt (fun u => Real.log D / Real.log u)
      (-(Real.log D / (x * Real.log x ^ 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le haz] at hx
    have hl := (hlog x hx.1).ne'
    have h := ((Real.hasDerivAt_log (hpos x hx.1).ne').inv hl).const_mul (Real.log D)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · have hx0 := (hpos x hx.1).ne'
      field_simp
  have hcont : ContinuousOn (fun x : ℝ => -(Real.log D / (x * Real.log x ^ 2)))
      (Set.uIcc a z) := by
    rw [Set.uIcc_of_le haz]
    refine (continuousOn_const.div
      (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_).neg
    · exact fun u hu => (hpos u hu.1).ne'
    · exact fun u hu => mul_ne_zero (hpos u hu.1).ne' (pow_ne_zero 2 (hlog u hu.1).ne')
  have hgc : ContinuousOn (fun t => Φ (t - 1))
      ((fun u => Real.log D / Real.log u) '' Set.uIcc a z) := by
    refine hΦc.comp (continuousOn_id.sub continuousOn_const) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le haz] at hu
    exact hmem u hu
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hgc
  have hint : ∫ u in a..z, Φ (Real.log D / Real.log u - 1) *
        (Real.log z / (u * Real.log u ^ 2)) =
      Real.log z / Real.log D *
        ∫ t in (Real.log D / Real.log z)..(Real.log D / Real.log a), Φ (t - 1) := by
    rw [intervalIntegral.integral_symm (Real.log D / Real.log a), ← hsubst, mul_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Function.comp_apply]
    field_simp
  rw [hint] at hmain
  exact hmain.trans_eq (by ring)

end LeanSieve.LinearSieve
