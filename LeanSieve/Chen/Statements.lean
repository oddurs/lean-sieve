/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.ChenSieve
public import LeanSieve.Chen.Constant
public import Challenge.RemainderSum
public import LeanSieve.Chen.Dimension
public import LeanSieve.Chen.RemainderSum

/-!
# The steps of Chen's argument: proofs of the statements

This file proves `Challenge.ChenWeightedInequality`, `Challenge.ShiftedPrimeSieveExists`,
`Challenge.ChenConstantBound` and `Challenge.ShiftedPrimeRemainderSum`. The statements count
with `Set.ncard` and sum with `finsum`. The proof files count with `Finset.card` and sum over
the finite set `primesBetween`. The first part of this file proves that the two forms are
equal. The second part collects the
theorems of `Weighted.lean`, `ShiftedPrimes.lean`, `MainTerm.lean`, `Dimension.lean`,
`Constant.lean` and `RemainderSum.lean`. Those files describe the arguments.
-/

public section

namespace LeanSieve

open Finset Challenge Chen

/-! ### The counts of the statements are the counts of the proofs -/

namespace Chen

/-- The condition of `Challenge.shiftedSifted` on the prime factors is `IsRough`. -/
theorem forall_mem_primeFactors_iff_isRough (z : ℝ) (a : ℕ) (ha : a ≠ 0) :
    (∀ r ∈ a.primeFactors, z ≤ (r : ℝ)) ↔ IsRough z a :=
  ⟨fun h r hr hra => h r (Nat.mem_primeFactors.mpr ⟨hr, hra, ha⟩),
    fun h r hr => h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)⟩

theorem ncard_shiftedSifted (N : ℕ) (z : ℝ) (q : ℕ) :
    (shiftedSifted N z q).ncard = siftedCountDvd N z q := by
  rw [siftedCountDvd, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff, shiftedSifted,
    forall_mem_primeFactors_iff_isRough z (p + 2) (Nat.succ_ne_zero _)]

theorem ncard_shiftedSifted_one (N : ℕ) (z : ℝ) :
    (shiftedSifted N z 1).ncard = siftedCount N z := by
  rw [ncard_shiftedSifted, siftedCountDvd_one]

theorem ncard_shiftedTriples (N : ℕ) (z y : ℝ) :
    (shiftedTriples N z y).ncard = tripleCount N z y := by
  rw [tripleCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff, shiftedTriples]
  rfl

theorem ncard_shiftedSquares (N : ℕ) (z y : ℝ) :
    (shiftedSquares N z y).ncard = squareCount N z y := by
  rw [squareCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  -- The second step unfolds `HasSquare`. The first step must see the filter before that.
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff]
  simp only [shiftedSquares, HasSquare, mem_primesBetween, Set.mem_ofPred_eq, and_assoc]

theorem ncard_shiftedPrimes (N m : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ m ∣ p + 2}.ncard = shiftedPrimeCount N m := by
  rw [shiftedPrimeCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff]

/-- The sum of the statement over the primes `q` with `z ≤ q < y` is the sum over
`primesBetween z y`. -/
theorem finsum_mem_primes_eq_sum (z y : ℝ) (g : ℕ → ℝ) :
    ∑ᶠ q ∈ {q : ℕ | q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y}, g q = ∑ q ∈ primesBetween z y, g q := by
  rw [← finsum_mem_coe_finset]
  congr 1
  ext q
  simp [mem_primesBetween]

end Chen

/-! ### The proofs of the statements -/

/-- Chen's weighted sieve inequality, and the bound for the count `E`. -/
theorem chenWeightedInequality : ChenWeightedInequality := fun N z y hz hzy hN => by
  rw [ncard_shiftedSifted_one, ncard_shiftedTriples, ncard_shiftedSquares, ncard_eq_p2Count,
    finsum_mem_primes_eq_sum]
  simp only [ncard_shiftedSifted]
  exact ⟨chen_weighted_inequality N hz hzy hN, squareCount_le N (zero_lt_one.trans hz) y⟩

/-- The sieve `shiftedPrimeSieve` has the properties of `Challenge.ShiftedPrimeSieveExists`. -/
theorem shiftedPrimeSieveExists : ShiftedPrimeSieveExists := by
  obtain ⟨L, -, hL⟩ := shiftedPrimeSieve_dimension_one
  obtain ⟨C, -, hC⟩ := abs_mainProduct_sub_le
  refine ⟨L, C, fun N z q X hz => ⟨Chen.shiftedPrimeSieve N z q X, rfl, fun p => ?_,
    fun p hp => nu_shiftedPrimeSieve_of_mem_primeFactors N z q X hp, ?_, fun d hd hqd => ?_,
    hL N z q X, ?_, ?_⟩⟩
  · rw [shiftedPrimeSieve_prodPrimes, primeFactors_oddPrimorial, mem_primesBetween_three]
  · rw [siftedSum_shiftedPrimeSieve N q X hz, ncard_shiftedSifted]
  · rw [rem_shiftedPrimeSieve N z q X hd hqd, ncard_shiftedPrimes]
  · rw [shiftedPrimeSieve_prodPrimes, primeFactors_oddPrimorial]
    exact half_lt_twinProduct z
  · rw [prod_primeFactors_shiftedPrimeSieve, shiftedPrimeSieve_prodPrimes,
      primeFactors_oddPrimorial]
    exact hC z hz

/-- The main terms of Chen's argument leave the constant `1 / 80`. -/
theorem chenConstantBound : ChenConstantBound := fun _ _ h =>
  chen_constant_ge h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2

/-- The Bombieri–Vinogradov theorem for the primes `p ≤ N` with `d ∣ p + 2`. -/
theorem shiftedPrimeRemainderSum : ShiftedPrimeRemainderSum := fun A hA => by
  obtain ⟨B, hB, C, hC, h⟩ := exists_sum_abs_shiftedPrimeCount_sub_le A hA
  refine ⟨B, hB, C, hC, fun N Q hN hQ => ?_⟩
  simp only [ncard_shiftedPrimes]
  exact h N hN Q hQ

end LeanSieve
