/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.TwinPrimes.Count
public import Mathlib.Analysis.PSeries

/-!
# Brun's theorem

The sum of the reciprocals of the twin primes converges. The proof splits the sum into the
blocks `[2 ^ k, 2 ^ (k + 1))` and bounds each block with `Challenge.TwinPrimeCountBound`.
-/

public section

namespace LeanSieve

open Finset Challenge

/-- Brun's theorem follows from the sieve bound for the number of twin primes. -/
theorem brunTheorem_of_countBound (h : TwinPrimeCountBound) : BrunTheorem := by
  obtain ⟨C, hC⟩ := h
  set f : ℕ → ℝ := fun p => if IsTwinPrime p then (1 : ℝ) / p else 0 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    split_ifs <;> positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D := 2 * C / Real.log 2 ^ 2 with hD
  -- The sum over one block.
  have hblock : ∀ k : ℕ, ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), f p ≤ D * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    calc ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), f p
        ≤ ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), if IsTwinPrime p then (1 : ℝ) / 2 ^ k else 0 := by
          refine sum_le_sum fun p hp => ?_
          simp only [hf]
          split_ifs
          · have h2k : (2 : ℝ) ^ k ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
            exact one_div_le_one_div_of_le hpow h2k
          · exact le_rfl
      _ = #((Ico (2 ^ k) (2 ^ (k + 1))).filter IsTwinPrime) * ((1 : ℝ) / 2 ^ k) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ twinPrimeCount (2 ^ (k + 1)) * ((1 : ℝ) / 2 ^ k) := by
          rw [twinPrimeCount]
          gcongr
          intro p hp
          simp only [mem_Ico, mem_Icc] at hp ⊢
          exact ⟨(Nat.one_le_two_pow).trans hp.1, hp.2.le⟩
      _ ≤ C * (2 ^ (k + 1) : ℕ) / Real.log (2 ^ (k + 1) : ℕ) ^ 2 * ((1 : ℝ) / 2 ^ k) := by
          gcongr
          exact hC _ (by calc 2 = 2 ^ 1 := rfl
                           _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = D * (1 / ((k : ℝ) + 1) ^ 2) := by
          push_cast
          rw [Real.log_pow, hD]
          push_cast
          field_simp
          ring
  -- The partial sums up to a power of two.
  have hpartial : ∀ K : ℕ, ∑ p ∈ range (2 ^ K), f p ≤
      ∑ k ∈ range K, D * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro K
    induction K with
    | zero => simp [hf, IsTwinPrime]
    | succ K ih =>
      rw [← sum_range_add_sum_Ico f (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)),
        sum_range_succ]
      exact add_le_add ih (hblock K)
  have hD0 : 0 ≤ D := by
    have := (sum_nonneg fun p _ => hf0 p).trans (hblock 0)
    simpa using this
  have hsum : Summable fun k : ℕ => D * (1 / ((k : ℝ) + 1) ^ 2) := by
    have h2 : Summable fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have := ((summable_nat_add_iff 1).mpr h2).mul_left D
    simpa using this
  refine summable_of_sum_range_le hf0 (c := ∑' k : ℕ, D * (1 / ((k : ℝ) + 1) ^ 2)) fun n => ?_
  calc ∑ p ∈ range n, f p ≤ ∑ p ∈ range (2 ^ n), f p :=
        sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le) fun p _ _ => hf0 p
    _ ≤ ∑ k ∈ range n, D * (1 / ((k : ℝ) + 1) ^ 2) := hpartial n
    _ ≤ _ := hsum.sum_le_tsum _ fun k _ => by positivity

/-- Brun's theorem: the sum of the reciprocals of the twin primes converges. -/
theorem brunTheorem : BrunTheorem := brunTheorem_of_countBound twinPrimeCountBound

end LeanSieve
