/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import PaperLib.NumberTheory.Sieve.BetaSieve

/-!
# The beta sieve weights at a general parameter

The linear sieve uses the beta sieve of Rosser and Iwaniec with `β = 2`. The formal-papers
project defines the weights `Nat.betaSieveWeight` for each real `β`. Its sieve bounds are for
`β = 9 κ + 1` only. This file gives the facts that hold for each `β ≥ 1`, so for `β = 2`.

## Main results

* `siftedSum_le_betaSieve`: the sifted sum is at most `X ∑ λ⁺ d * g d` plus the sum of
  `|rem d|` over `d < D`.
* `betaSieve_le_siftedSum`: the sifted sum is at least `X ∑ λ⁻ d * g d` minus that sum.
* `sum_betaSieveWeight_mul_sub_prod`: `∑ λ± d * g d - V` is `±` the sum of the boundary sums
  `boundarySum … m` over `m`.
* `boundarySum_true_zero`: the first boundary sum of the upper sieve is
  `V (D ^ (1 / (β + 1))) - V (z)`.
* `boundarySum_eq_zero_of_odd`, `boundarySum_eq_zero_of_even`: the boundary sum is zero when
  `m` has the wrong parity. So the upper sieve has the terms with `m` even only.
* `boundarySum_nonneg`: each boundary sum is nonnegative.

In the notation of the sources, `boundarySum upper P g D 2 (n - 1)` is `T_n (D, z)` when `P`
is the product of the sifting primes below `z`. The sum is over the primes
`p_n < … < p_1 < z` with `p_1 ⋯ p_{n-1} p_n ^ 3 ≥ D` and with `p_1 ⋯ p_{m-1} p_m ^ 3 < D`
for the `m < n` of the parity of `n`. The term is `g (p_1 ⋯ p_n) V (p_n)`.

## A caution on the lower weights

The lower weights are zero outside the divisors of `P`. So `∑ d ∣ n, λ⁻ d = 1` for an `n > 1`
that is coprime to `P`. The lower weights are not `BoundingSieve.IsLowerMoebius`, see
`not_isLowerMoebius_betaSieveWeight_false`. The correct inequality compares with the indicator
of `Nat.Coprime n P`. It is `Nat.sum_divisors_betaSieveWeight_false_le` of formal-papers.

## Sources

The proofs of the two sieve inequalities repeat the proofs of
`BoundingSieve.siftedSum_le_betaSieve_upper` and `BoundingSieve.betaSieve_lower_le_siftedSum`
of formal-papers without the step that bounds the main sum. The identity is
`Nat.sum_divisors_betaSieveWeight_mul_sub_prod` of formal-papers, split by the number of
prime factors. It is the identity `G (z, λ±) = V (z) ± ∑ T_n (D, z)` in M. Bordignon,
D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and the linear
sieve*, arXiv:2207.09452, Section 2.4, in the proof of the proposition on `G (z, λ±)`. That
text takes the identity from Lemma 9.3 of M. B. Nathanson, *Additive Number Theory: The
Classical Bases*. This project did not read that book.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Finset Nat

/-! ### The sieve inequalities -/

/-- The upper beta sieve for a `BoundingSieve`, for each `β ≥ 1`. The remainder sum is over
the `d < D`. -/
theorem siftedSum_le_betaSieve (S : BoundingSieve) {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β) :
    S.siftedSum ≤
      S.totalMass * ∑ d ∈ S.prodPrimes.divisors, betaSieveWeight true S.prodPrimes D β d * S.nu d +
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d| := by
  have h1 := S.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (isUpperMoebius_betaSieveWeight_true S.prodPrimes_squarefree D β)
  have herr : S.errSum (betaSieveWeight true S.prodPrimes D β) ≤
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d| := by
    rw [BoundingSieve.errSum, ← sum_subset (filter_subset (fun d : ℕ => (d : ℝ) < D) _)
      fun d hd hnot => by
        have hle : D ≤ (d : ℝ) := le_of_not_gt fun hlt => hnot (mem_filter.mpr ⟨hd, hlt⟩)
        rw [betaSieveWeight_true_eq_zero_of_le hD hβ hle, abs_zero, zero_mul]]
    exact sum_le_sum fun d _ =>
      mul_le_of_le_one_left (abs_nonneg _) (abs_betaSieveWeight_le_one _ _ _ _ _)
  have hmain : S.mainSum (betaSieveWeight true S.prodPrimes D β) =
      ∑ d ∈ S.prodPrimes.divisors, betaSieveWeight true S.prodPrimes D β d * S.nu d := rfl
  rw [hmain] at h1
  linarith

/-- The lower beta sieve for a `BoundingSieve`, for each `β ≥ 1`. All primes of `P` are
below `D`. The remainder sum is over the `d < D`. -/
theorem betaSieve_le_siftedSum (S : BoundingSieve) {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hpD : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < D) :
    S.totalMass * ∑ d ∈ S.prodPrimes.divisors, betaSieveWeight false S.prodPrimes D β d * S.nu d -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d| ≤
      S.siftedSum := by
  set w := betaSieveWeight false S.prodPrimes D β with hw
  have hsifted : ∑ d ∈ S.prodPrimes.divisors, w d * S.multSum d ≤ S.siftedSum := by
    have heq : ∑ d ∈ S.prodPrimes.divisors, w d * S.multSum d =
        ∑ n ∈ S.support, S.weights n * ∑ d ∈ (Nat.gcd n S.prodPrimes).divisors, w d := by
      trans ∑ n ∈ S.support, ∑ d ∈ S.prodPrimes.divisors,
        if d ∣ n then S.weights n * w d else 0
      · rw [sum_comm]
        simp_rw [BoundingSieve.multSum, ← sum_filter, mul_sum, mul_comm]
      · simp_rw [mul_sum, ← sum_filter]
        exact sum_congr rfl fun n _ => sum_congr (by
          rw [← Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero (Nat.gcd_dvd_right _ _)]
          ext x; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ => rfl
    rw [heq, S.siftedSum_eq_sum_support_mul_ite]
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (S.weights_nonneg n)
    simpa [Nat.Coprime, Nat.gcd_comm] using
      sum_divisors_gcd_betaSieveWeight_false_le S.prodPrimes_squarefree D β n
  have hsplit : ∑ d ∈ S.prodPrimes.divisors, w d * S.multSum d =
      S.totalMass * (∑ d ∈ S.prodPrimes.divisors, w d * S.nu d) +
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), w d * S.rem d := by
    rw [← sum_divisors_betaSieveWeight_false_eq_filter_lt S.prodPrimes_ne_zero hD hβ hpD S.rem,
      mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by rw [BoundingSieve.rem]; ring
  have hrem : -(∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |S.rem d|) ≤
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), w d * S.rem d := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun d _ => ?_
    linarith [(abs_le.mp ((abs_mul (w d) (S.rem d)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (abs_betaSieveWeight_le_one _ _ _ _ _)))).1]
  linarith

/-- The lower beta sieve weights are not lower Möbius weights in the sense of
`BoundingSieve.IsLowerMoebius`. The weights are zero outside the divisors of `P`, and the
divisor sum at a prime that does not divide `P` is 1. -/
theorem not_isLowerMoebius_betaSieveWeight_false (D β : ℝ) :
    ¬ BoundingSieve.IsLowerMoebius (betaSieveWeight false 1 D β) := by
  intro h
  have h2 := h 2
  rw [Nat.prime_two.divisors, sum_pair (by norm_num), betaSieveWeight_one,
    betaSieveWeight_of_not_dvd (by norm_num)] at h2
  norm_num at h2

/-! ### The boundary sums -/

/-- The part of the Buchstab boundary sum of the beta sieve in which the divisor `a` has `m`
prime factors. The sum is over the primes `p ∣ P` and the divisors `a` of the product of the
primes of `P` above `p` such that `(a, p)` is a stopped pair. The term is
`g p * V p * g a`, where `V p` is the product of `1 - g q` over the primes `q ∣ P` below
`p`. -/
noncomputable def boundarySum (upper : Bool) (P : ℕ) (g : ℕ → ℝ) (D β : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
    ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
      IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = m, g a

/-- A divisor of the product of the primes of `P` above `p` has fewer prime factors than
`P`. -/
theorem card_primeFactors_lt_of_dvd_prod {P p a : ℕ} (hp : p ∈ P.primeFactors)
    (ha : a ∣ ∏ q ∈ P.primeFactors with p < q, q) :
    a.primeFactors.card < P.primeFactors.card := by
  have hsub : a.primeFactors ⊆ P.primeFactors.filter (p < ·) := by
    have hQ : (∏ q ∈ P.primeFactors with p < q, q).primeFactors = P.primeFactors.filter (p < ·) :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1
    rw [← hQ]
    exact Nat.primeFactors_mono ha (prod_ne_zero_iff.2 fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1).ne_zero)
  refine (card_le_card hsub).trans_lt (card_lt_card ?_)
  exact ⟨filter_subset _ _, fun h => lt_irrefl p (mem_filter.1 (h hp)).2⟩

/-- The main term identity of the beta sieve, split by the number of prime factors:
`∑ λ± d * g d - V` is `±` the sum of the boundary sums. -/
theorem sum_betaSieveWeight_mul_sub_prod {upper : Bool} {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g) :
    (∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) -
        ∏ q ∈ P.primeFactors, (1 - g q) =
      (if upper then (1 : ℝ) else -1) *
        ∑ m ∈ range P.primeFactors.card, boundarySum upper P g D β m := by
  rw [sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg]
  congr 1
  simp_rw [boundarySum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun a : ℕ => a.primeFactors.card)
    (t := range P.primeFactors.card) fun a ha =>
      mem_range.2 (card_primeFactors_lt_of_dvd_prod hp (Nat.dvd_of_mem_divisors
        (mem_filter.1 ha).1))]
  exact sum_congr rfl fun m _ => by rw [filter_filter]

/-- The first boundary sum of the upper sieve: `T_1 (D, z) = V (D ^ (1 / (β + 1))) - V (z)`.
The first product is over the primes `q ∣ P` with `q ^ (β + 1) < D`. -/
theorem boundarySum_true_zero (P : ℕ) {g : ℕ → ℝ} (hg : g 1 = 1) (D : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    boundarySum true P g D β 0 =
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) ^ (β + 1) < D), (1 - g q) -
        ∏ q ∈ P.primeFactors, (1 - g q) := by
  have hinner : ∀ p ∈ P.primeFactors,
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair true D β a p ∧ a.primeFactors.card = 0, g a =
      if D ≤ (p : ℝ) ^ (β + 1) then 1 else 0 := by
    intro p hp
    have hQ : (∏ q ∈ P.primeFactors with p < q, q) ≠ 0 := prod_ne_zero_iff.2 fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1).ne_zero
    have hset : ((∏ q ∈ P.primeFactors with p < q, q).divisors.filter fun a =>
        IsBetaSieveStoppedPair true D β a p ∧ a.primeFactors.card = 0) =
        if D ≤ (p : ℝ) ^ (β + 1) then {1} else ∅ := by
      ext a
      simp only [mem_filter, Nat.mem_divisors, Finset.card_eq_zero, Nat.primeFactors_eq_empty]
      split_ifs with hD
      · simp only [mem_singleton]
        constructor
        · rintro ⟨⟨ha, -⟩, -, rfl | rfl⟩
          · exact absurd (Nat.eq_zero_of_zero_dvd ha) hQ
          · rfl
        · rintro rfl
          exact ⟨⟨one_dvd _, hQ⟩, ⟨isBetaSieveDivisor_one _ _ _,
            Nat.prime_of_mem_primeFactors hp, by simp, by simpa using hD⟩, Or.inr rfl⟩
      · simp only [notMem_empty, iff_false]
        rintro ⟨⟨ha, -⟩, hs, rfl | rfl⟩
        · exact hQ (Nat.eq_zero_of_zero_dvd ha)
        · exact hD (by simpa using hs.2.2.2)
    rw [hset]
    split_ifs <;> simp [hg]
  have hsplit : ∀ p ∈ P.primeFactors, D ≤ (p : ℝ) ^ (β + 1) →
      P.primeFactors.filter (· < p) =
        (P.primeFactors.filter fun q : ℕ => (q : ℝ) ^ (β + 1) < D) ∪
          (P.primeFactors.filter fun q : ℕ => D ≤ (q : ℝ) ^ (β + 1)).filter (· < p) := by
    intro p _ hpD
    ext q
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hq, hqp⟩
      by_cases h : (q : ℝ) ^ (β + 1) < D
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨⟨hq, not_lt.1 h⟩, hqp⟩
    · rintro (⟨hq, h⟩ | ⟨⟨hq, -⟩, hqp⟩)
      · refine ⟨hq, ?_⟩
        by_contra hle
        have := Real.rpow_le_rpow (Nat.cast_nonneg p) (Nat.cast_le.2 (not_lt.1 hle))
          (by linarith : 0 ≤ β + 1)
        linarith
      · exact ⟨hq, hqp⟩
  have hdisj : ∀ p : ℕ, Disjoint (P.primeFactors.filter fun q : ℕ => (q : ℝ) ^ (β + 1) < D)
      ((P.primeFactors.filter fun q : ℕ => D ≤ (q : ℝ) ^ (β + 1)).filter (· < p)) :=
    fun p => disjoint_left.2 fun q hq hq' =>
      absurd (mem_filter.1 hq).2 (not_lt.2 (mem_filter.1 (mem_filter.1 hq').1).2)
  calc boundarySum true P g D β 0
      = ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          (if D ≤ (p : ℝ) ^ (β + 1) then 1 else 0) :=
        sum_congr rfl fun p hp => by rw [hinner p hp]
    _ = ∑ p ∈ P.primeFactors.filter (fun p : ℕ => D ≤ (p : ℝ) ^ (β + 1)),
          g p * ∏ q ∈ P.primeFactors with q < p, (1 - g q) := by
        rw [sum_filter]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
    _ = ∑ p ∈ P.primeFactors.filter (fun p : ℕ => D ≤ (p : ℝ) ^ (β + 1)),
          (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) ^ (β + 1) < D), (1 - g q)) *
            (g p * ∏ q ∈ (P.primeFactors.filter fun q : ℕ => D ≤ (q : ℝ) ^ (β + 1)).filter (· < p),
              (1 - g q)) :=
        sum_congr rfl fun p hp => by
          rw [hsplit p (mem_filter.1 hp).1 (mem_filter.1 hp).2, prod_union (hdisj p)]
          ring
    _ = (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) ^ (β + 1) < D), (1 - g q)) *
          (1 - ∏ q ∈ P.primeFactors.filter (fun q : ℕ => D ≤ (q : ℝ) ^ (β + 1)), (1 - g q)) := by
        rw [← mul_sum, sum_mul_prod_lt_eq_one_sub_prod]
    _ = _ := by
        rw [mul_sub, mul_one, ← prod_filter_mul_prod_filter_not P.primeFactors
          (fun q : ℕ => (q : ℝ) ^ (β + 1) < D)]
        simp only [not_lt]

/-- The upper boundary sum is zero when `m` is odd. -/
theorem boundarySum_eq_zero_of_odd {P : ℕ} {g : ℕ → ℝ} {D β : ℝ} {m : ℕ} (hm : Odd m) :
    boundarySum true P g D β m = 0 := by
  refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  obtain ⟨hs, rfl⟩ := (mem_filter.1 ha).2
  exact absurd (by simpa using hs.2.2.1) (Nat.not_even_iff_odd.2 hm)

/-- The lower boundary sum is zero when `m` is even. -/
theorem boundarySum_eq_zero_of_even {P : ℕ} {g : ℕ → ℝ} {D β : ℝ} {m : ℕ} (hm : Even m) :
    boundarySum false P g D β m = 0 := by
  refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  obtain ⟨hs, rfl⟩ := (mem_filter.1 ha).2
  exact absurd (by simpa using hs.2.2.1) (Nat.not_odd_iff_even.2 hm)

/-- Each boundary sum is nonnegative when `0 ≤ g p ≤ 1` for the primes `p ∣ P`. -/
theorem boundarySum_nonneg {upper : Bool} {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    (hg : IsMultiplicativeOnDivisors P g) (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1)
    (D β : ℝ) (m : ℕ) : 0 ≤ boundarySum upper P g D β m := by
  refine sum_nonneg fun p hp => mul_nonneg (mul_nonneg (hgp p hp).1
    (prod_nonneg fun q hq => sub_nonneg.2 (hgp q (mem_filter.1 hq).1).2))
    (sum_nonneg fun a ha => ?_)
  have haP : a ∣ P := (Nat.dvd_of_mem_divisors (mem_filter.1 ha).1).trans
    ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_of_squarefree hP).dvd)
  rw [hg.eq_prod_primeFactors hP haP]
  exact prod_nonneg fun q hq => (hgp q (Nat.primeFactors_mono haP hP.ne_zero hq)).1

end LeanSieve.LinearSieve
