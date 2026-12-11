/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.Induction
public import LeanSieve.LinearSieve.Series

/-!
# The main term of the beta sieve with `β = 2`

Let `P` be squarefree with all primes below `y`, and let `V` be the product of `1 - g q` over
the primes `q ∣ P`. This file bounds the main sums `∑ d ∣ P, λ± d * g d` of the beta sieve
with `β = 2` and level `D`, with the series `A = seriesUpper` and `B = seriesLower` of the
functions `f_n`.

## Main results

* `sum_betaSieveWeight_true_le`: `∑ λ⁺ d * g d ≤ V * (A s + ε * tauSum ε * exp 2 * h s)` for
  `1 ≤ s`.
* `le_sum_betaSieveWeight_false`: `V * (B s - ε * tauSum ε * exp 2 * h s) ≤ ∑ λ⁻ d * g d` for
  `2 ≤ s`.
* `sum_betaSieveWeight_true_le_of_le`, `le_sum_betaSieveWeight_false_of_le`: the two bounds
  with the constant `36000` for `0 ≤ ε ≤ 1 / 200`.

Here `s = log D / log y`, `h` is `weight`, and the hypothesis on `g` is the hypothesis of
`boundarySum_le`. The constant `tauSum ε` is `(3 + 12 * (1 + ε) / (1 - α)) / (1 - ρ)`,
with `α = weightConst` and `ρ = tauRatio ε`. The two bounds with `tauSum ε` need `ρ < 1`.

This file does not prove that `A` and `B` are the linear sieve functions `F` and `f`.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452, Section 2.4, the proposition on `G (z, λ±)`. The proof
here is the proof of that text: the identity `sum_betaSieveWeight_mul_sub_prod`, then
`boundarySum_le` for each term. The constant of that text is the sum of the `τ_n` of one
parity. The constant here is a bound for the sum of all `τ_n`, and the `τ_n` here are larger
than the `τ_n` of the text.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Finset Real

/-! ### Sums over one parity -/

/-- A sum over the even numbers below `N` is at most the series over all even numbers. -/
theorem sum_filter_even_le_tsum {F : ℕ → ℝ} (h0 : ∀ k, 0 ≤ F (2 * k))
    (hsum : Summable fun k => F (2 * k)) (N : ℕ) :
    ∑ m ∈ (range N).filter Even, F m ≤ ∑' k, F (2 * k) :=
  calc ∑ m ∈ (range N).filter Even, F m
      = ∑ m ∈ (range N).filter Even, F (2 * (m / 2)) :=
        sum_congr rfl fun m hm => by rw [Nat.two_mul_div_two_of_even (mem_filter.1 hm).2]
    _ = ∑ k ∈ ((range N).filter Even).image (· / 2), F (2 * k) := by
        rw [sum_image]
        intro a ha b hb hab
        have h1 := Nat.two_mul_div_two_of_even (mem_filter.1 (mem_coe.1 ha)).2
        have h2 := Nat.two_mul_div_two_of_even (mem_filter.1 (mem_coe.1 hb)).2
        simp only at hab
        lia
    _ ≤ ∑' k, F (2 * k) := hsum.sum_le_tsum _ fun k _ => h0 k

/-- A sum over the odd numbers below `N` is at most the series over all odd numbers. -/
theorem sum_filter_odd_le_tsum {F : ℕ → ℝ} (h0 : ∀ k, 0 ≤ F (2 * k + 1))
    (hsum : Summable fun k => F (2 * k + 1)) (N : ℕ) :
    ∑ m ∈ (range N).filter Odd, F m ≤ ∑' k, F (2 * k + 1) :=
  calc ∑ m ∈ (range N).filter Odd, F m
      = ∑ m ∈ (range N).filter Odd, F (2 * (m / 2) + 1) :=
        sum_congr rfl fun m hm => by
          rw [Nat.two_mul_div_two_add_one_of_odd (mem_filter.1 hm).2]
    _ = ∑ k ∈ ((range N).filter Odd).image (· / 2), F (2 * k + 1) := by
        rw [sum_image]
        intro a ha b hb hab
        have h1 := Nat.two_mul_div_two_add_one_of_odd (mem_filter.1 (mem_coe.1 ha)).2
        have h2 := Nat.two_mul_div_two_add_one_of_odd (mem_filter.1 (mem_coe.1 hb)).2
        simp only at hab
        lia
    _ ≤ ∑' k, F (2 * k + 1) := hsum.sum_le_tsum _ fun k _ => h0 k

/-! ### The constant -/

/-- The sum of the `τ_n` over a part of the `n ≤ N` is at most `tauSum ε`. -/
theorem sum_filter_sieveTau_le {ε : ℝ} (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (N : ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ m ∈ (range N).filter p, sieveTau ε (m + 1) ≤ tauSum ε :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun m _ _ => sieveTau_nonneg hε (m + 1)).trans (sum_sieveTau_le hε hρ N)

/-! ### The boundary sums of one sieve -/

section

variable {P : ℕ} {g : ℕ → ℝ} {ε y D : ℝ}

/-- The sum of the boundary sums of the upper sieve. -/
theorem sum_boundarySum_true_le (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (hP : Squarefree P)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 1 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) (N : ℕ) :
    ∑ m ∈ range N, boundarySum true P g D 2 m ≤ (∏ q ∈ P.primeFactors, (1 - g q)) *
      (oddSum (log D / log y) + ε * tauSum ε * exp 2 * weight (log D / log y)) := by
  set s := log D / log y with hsdef
  have hV0 : 0 ≤ ∏ q ∈ P.primeFactors, (1 - g q) :=
    prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hw := weight_pos s
  have hE := exp_pos 2
  have hterm : ∀ m ∈ (range N).filter Even, boundarySum true P g D 2 m ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (sieveIter (m + 1) s + ε * sieveTau ε (m + 1) * exp 2 * weight s) := by
    intro m hm
    have hm' := (mem_filter.1 hm).2
    have hd : iterDom (m + 1) = 1 := by simp [iterDom, Nat.even_add_one, hm']
    have h := boundarySum_le hε m hP hg hgp hPy hy hD (by rw [hd]; exact hs) hV
    rwa [decide_eq_true hm'] at h
  calc ∑ m ∈ range N, boundarySum true P g D 2 m
      = ∑ m ∈ (range N).filter Even, boundarySum true P g D 2 m :=
        (sum_subset (filter_subset _ _) fun m hm hnot => boundarySum_eq_zero_of_odd
          (Nat.not_even_iff_odd.1 fun he => hnot (mem_filter.2 ⟨hm, he⟩))).symm
    _ ≤ ∑ m ∈ (range N).filter Even, (∏ q ∈ P.primeFactors, (1 - g q)) *
          (sieveIter (m + 1) s + ε * sieveTau ε (m + 1) * exp 2 * weight s) :=
        sum_le_sum hterm
    _ = (∏ q ∈ P.primeFactors, (1 - g q)) *
          (∑ m ∈ (range N).filter Even, sieveIter (m + 1) s +
            ε * (∑ m ∈ (range N).filter Even, sieveTau ε (m + 1)) * exp 2 * weight s) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hV0
        · exact sum_filter_even_le_tsum (F := fun m => sieveIter (m + 1) s)
            (fun k => sieveIter_nonneg (by lia) (by linarith)) (summable_sieveIter_odd hs) N
        · have h := sum_filter_sieveTau_le hε hρ N Even
          gcongr

/-- The sum of the boundary sums of the lower sieve. -/
theorem sum_boundarySum_false_le (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (hP : Squarefree P)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 2 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) (N : ℕ) :
    ∑ m ∈ range N, boundarySum false P g D 2 m ≤ (∏ q ∈ P.primeFactors, (1 - g q)) *
      (evenSum (log D / log y) + ε * tauSum ε * exp 2 * weight (log D / log y)) := by
  set s := log D / log y with hsdef
  have hV0 : 0 ≤ ∏ q ∈ P.primeFactors, (1 - g q) :=
    prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hw := weight_pos s
  have hE := exp_pos 2
  have hterm : ∀ m ∈ (range N).filter Odd, boundarySum false P g D 2 m ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (sieveIter (m + 1) s + ε * sieveTau ε (m + 1) * exp 2 * weight s) := by
    intro m hm
    have hm' := Nat.not_even_iff_odd.2 (mem_filter.1 hm).2
    have hd : iterDom (m + 1) = 2 := by simp [iterDom, Nat.even_add_one, hm']
    have h := boundarySum_le hε m hP hg hgp hPy hy hD (by rw [hd]; exact hs) hV
    rwa [decide_eq_false hm'] at h
  calc ∑ m ∈ range N, boundarySum false P g D 2 m
      = ∑ m ∈ (range N).filter Odd, boundarySum false P g D 2 m :=
        (sum_subset (filter_subset _ _) fun m hm hnot => boundarySum_eq_zero_of_even
          (Nat.not_odd_iff_even.1 fun ho => hnot (mem_filter.2 ⟨hm, ho⟩))).symm
    _ ≤ ∑ m ∈ (range N).filter Odd, (∏ q ∈ P.primeFactors, (1 - g q)) *
          (sieveIter (m + 1) s + ε * sieveTau ε (m + 1) * exp 2 * weight s) :=
        sum_le_sum hterm
    _ = (∏ q ∈ P.primeFactors, (1 - g q)) *
          (∑ m ∈ (range N).filter Odd, sieveIter (m + 1) s +
            ε * (∑ m ∈ (range N).filter Odd, sieveTau ε (m + 1)) * exp 2 * weight s) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hV0
        · exact sum_filter_odd_le_tsum (F := fun m => sieveIter (m + 1) s)
            (fun k => sieveIter_nonneg (by lia) (by linarith)) (summable_sieveIter_even hs) N
        · have h := sum_filter_sieveTau_le hε hρ N Odd
          gcongr

/-! ### The main term -/

/-- The main term of the upper beta sieve with `β = 2`:
`∑ λ⁺ d * g d ≤ V * (A s + ε * tauSum ε * exp 2 * h s)` for `1 ≤ s = log D / log y`. -/
theorem sum_betaSieveWeight_true_le (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (hP : Squarefree P)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 1 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    ∑ d ∈ P.divisors, Nat.betaSieveWeight true P D 2 d * g d ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (seriesUpper (log D / log y) + ε * tauSum ε * exp 2 * weight (log D / log y)) := by
  have hid := sum_betaSieveWeight_mul_sub_prod (upper := true) hP D 2 hg
  have hsum := sum_boundarySum_true_le hε hρ hP hg hgp hPy hy hD hs hV P.primeFactors.card
  simp only [↓reduceIte, one_mul] at hid
  rw [seriesUpper]
  linarith

/-- The main term of the lower beta sieve with `β = 2`:
`V * (B s - ε * tauSum ε * exp 2 * h s) ≤ ∑ λ⁻ d * g d` for `2 ≤ s = log D / log y`. -/
theorem le_sum_betaSieveWeight_false (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (hP : Squarefree P)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 2 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    (∏ q ∈ P.primeFactors, (1 - g q)) *
        (seriesLower (log D / log y) - ε * tauSum ε * exp 2 * weight (log D / log y)) ≤
      ∑ d ∈ P.divisors, Nat.betaSieveWeight false P D 2 d * g d := by
  have hid := sum_betaSieveWeight_mul_sub_prod (upper := false) hP D 2 hg
  have hsum := sum_boundarySum_false_le hε hρ hP hg hgp hPy hy hD hs hV P.primeFactors.card
  simp only [Bool.false_eq_true, ↓reduceIte] at hid
  rw [seriesLower]
  linarith

/-- The main term of the upper beta sieve with `β = 2`, for `0 ≤ ε ≤ 1 / 200`:
`∑ λ⁺ d * g d ≤ V * (A s + 36000 * ε * exp 2 * h s)`. -/
theorem sum_betaSieveWeight_true_le_of_le (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hP : Squarefree P) (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 1 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    ∑ d ∈ P.divisors, Nat.betaSieveWeight true P D 2 d * g d ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (seriesUpper (log D / log y) + 36000 * ε * exp 2 * weight (log D / log y)) := by
  have hV0 : 0 ≤ ∏ q ∈ P.primeFactors, (1 - g q) :=
    prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hw := weight_pos (log D / log y)
  have hE := exp_pos 2
  have hτ := tauSum_le hε hε'
  refine (sum_betaSieveWeight_true_le hε (by linarith [tauRatio_lt_one hε hε']) hP hg hgp hPy
    hy hD hs hV).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hV0)
  rw [mul_comm 36000 ε]
  gcongr

/-- The main term of the lower beta sieve with `β = 2`, for `0 ≤ ε ≤ 1 / 200`:
`V * (B s - 36000 * ε * exp 2 * h s) ≤ ∑ λ⁻ d * g d`. -/
theorem le_sum_betaSieveWeight_false_of_le (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hP : Squarefree P) (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 2 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    (∏ q ∈ P.primeFactors, (1 - g q)) *
        (seriesLower (log D / log y) - 36000 * ε * exp 2 * weight (log D / log y)) ≤
      ∑ d ∈ P.divisors, Nat.betaSieveWeight false P D 2 d * g d := by
  have hV0 : 0 ≤ ∏ q ∈ P.primeFactors, (1 - g q) :=
    prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hw := weight_pos (log D / log y)
  have hE := exp_pos 2
  have hτ := tauSum_le hε hε'
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hV0)
    (le_sum_betaSieveWeight_false hε (by linarith [tauRatio_lt_one hε hε']) hP hg hgp hPy
      hy hD hs hV)
  rw [mul_comm 36000 ε]
  gcongr

end

end LeanSieve.LinearSieve
