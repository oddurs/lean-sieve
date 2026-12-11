/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.TwinPrimes
public import LeanSieve.TwinPrimes.BoundingSum
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.Selberg

/-!
# The sieve upper bound for twin primes

The number of twin primes below `N` is at most `z + 64 * N / (log z) ^ 2 + z * (1 + log z) ^ 6`
for each `z > 1`. With `z = N ^ (1 / 4)` this gives `Challenge.TwinPrimeCountBound`.
-/

public section

namespace LeanSieve

open Finset BoundingSieve SelbergSieve Sieve TwinPrimes Challenge

/-- The twin primes below `N` number at most `z` plus the sifted sum of the sieve. -/
theorem TwinPrimes.card_twin_le_siftedSum (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (#((range N).filter IsTwinPrime) : ℝ) ≤
      z + siftedSum (s := (twinSieve N z hz).toBoundingSieve) := by
  rw [siftedSum_eq (twinSieve N z hz) (fun _ _ => rfl) z hz rfl,
    ← card_filter_add_card_filter_not (p := fun p : ℕ => (p : ℝ) ≤ z), filter_filter,
    filter_filter]
  push_cast
  refine add_le_add ?_ (Nat.cast_le.mpr ?_)
  · calc (#((range N).filter fun p => IsTwinPrime p ∧ (p : ℝ) ≤ z) : ℝ)
        ≤ #(Icc 1 ⌊z⌋₊) := by
          gcongr
          intro p hp
          simp only [mem_filter, mem_Icc] at hp ⊢
          exact ⟨hp.2.1.1.one_le, Nat.le_floor hp.2.2⟩
      _ = ⌊z⌋₊ := by simp
      _ ≤ z := Nat.floor_le (by linarith)
  · refine card_le_card_of_injOn (fun n => n * (n + 2)) ?_ (value_injective.injOn)
    intro p hp
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, not_le] at hp
    obtain ⟨hpN, ⟨hp1, hp2⟩, hzp⟩ := hp
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨mem_image.mpr ⟨p, mem_range.mpr hpN, rfl⟩, fun q hq hqz hdvd => ?_⟩
    rcases hq.dvd_mul.mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp1).mp h] at hqz
      linarith
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp2).mp h] at hqz
      push_cast at hqz
      linarith

/-- The Selberg sieve bound for twin primes, with a free sieve level `z`. -/
theorem TwinPrimes.card_twin_le (N : ℕ) (z : ℝ) (hz : 1 < z) :
    (#((range N).filter IsTwinPrime) : ℝ) ≤
      z + 64 * N / Real.log z ^ 2 + z * (1 + Real.log z) ^ 6 := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hS := selbergBoundingSum_ge N z hz.le
  have hsel := selberg_bound_simple (twinSieve N z hz.le)
  have hrem := rem_sum_le N z hz.le
  have hmain : (N : ℝ) / (twinSieve N z hz.le).selbergBoundingSum ≤
      64 * N / Real.log z ^ 2 := by
    rw [show 64 * (N : ℝ) / Real.log z ^ 2 = N / (Real.log z ^ 2 / 64) by ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hS
  have h := hsel.trans (add_le_add hmain hrem)
  linarith [card_twin_le_siftedSum N z hz.le]

/-- The number of twin primes up to `N` is `O(N / (log N) ^ 2)`. -/
theorem twinPrimeCountBound : TwinPrimeCountBound := by
  refine ⟨1024 * (3 + 8 ^ 6), fun N hN => ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨t, ht, htN⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 32 = N := by
    refine ⟨(N : ℝ) ^ ((32 : ℕ) : ℝ)⁻¹, ?_, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
    exact Real.one_lt_rpow hN1 (by norm_num)
  have ht0 : (0 : ℝ) < t := by linarith
  set L := Real.log t with hL
  have hLpos : 0 < L := Real.log_pos ht
  have hLt : L ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hz : (1 : ℝ) < t ^ 8 := one_lt_pow₀ ht (by norm_num)
  have hcount : (twinPrimeCount N : ℝ) ≤ #((range (N + 1)).filter IsTwinPrime) := by
    rw [twinPrimeCount]
    gcongr
    intro p hp
    simp only [mem_Icc, mem_range] at hp ⊢
    omega
  have hsieve := TwinPrimes.card_twin_le (N + 1) (t ^ 8) hz
  rw [Real.log_pow] at hsieve
  rw [← htN, Real.log_pow]
  push_cast at hsieve ⊢
  rw [← htN] at hsieve
  -- Every term is a multiple of `Q`.
  set Q := t ^ 32 / L ^ 2 with hQ
  have hL2 : L ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hLpos.le (by linarith) 2
  have hL2pos : 0 < L ^ 2 := by positivity
  have h1 : t ^ 8 ≤ Q := by
    rw [hQ, le_div_iff₀ hL2pos]
    calc t ^ 8 * L ^ 2 ≤ t ^ 8 * t ^ 2 := by gcongr
      _ = t ^ 10 := by ring
      _ ≤ t ^ 32 := pow_le_pow_right₀ ht.le (by norm_num)
  have h2 : 64 * (t ^ 32 + 1) / (8 * L) ^ 2 ≤ 2 * Q := by
    rw [hQ, show 64 * (t ^ 32 + 1) / (8 * L) ^ 2 = (t ^ 32 + 1) / L ^ 2 by field_simp; ring,
      ← mul_div_assoc]
    gcongr
    have : (1 : ℝ) ≤ t ^ 32 := one_le_pow₀ ht.le
    linarith
  have h3 : t ^ 8 * (1 + 8 * L) ^ 6 ≤ 8 ^ 6 * Q := by
    rw [hQ, ← mul_div_assoc, le_div_iff₀ hL2pos]
    calc t ^ 8 * (1 + 8 * L) ^ 6 * L ^ 2 ≤ t ^ 8 * (8 * t) ^ 6 * t ^ 2 := by
          gcongr
          linarith
      _ = 8 ^ 6 * t ^ 16 := by ring
      _ ≤ 8 ^ 6 * t ^ 32 := by
          gcongr
          · exact ht.le
          · norm_num
  have hgoal : 1024 * (3 + 8 ^ 6) * t ^ 32 / (32 * L) ^ 2 = (3 + 8 ^ 6) * Q := by
    rw [hQ]
    field_simp
    ring
  rw [hgoal]
  linarith

end LeanSieve
