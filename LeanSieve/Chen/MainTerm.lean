/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.ShiftedPrimes

/-!
# The main term of the sieve for the shifted primes

The main term of the sieve `shiftedPrimeSieve` is `X * mainProduct z`. This file defines

* `mainProduct z`: the product of `1 - 1 / (p - 1)` over the odd primes `p < z`.
* `twinProduct z`: the product of `1 - 1 / (p - 1) ^ 2` over the odd primes `p < z`. It is
  the partial product of the twin prime constant.

The main results:

* `prod_primeFactors_shiftedPrimeSieve`: the product of `1 - nu p` over the sieving primes is
  `mainProduct z`.
* `mainProduct_eq`: `mainProduct z` is `twinProduct z` times the product of `1 - 1 / p` over
  the odd primes `p < z`.
* `mainProduct_eq_two_mul`: for `2 < z`, `mainProduct z` is `2 * twinProduct z` times the
  product of `1 - 1 / p` over all primes `p < z`.
* `half_lt_twinProduct`: `1 / 2 < twinProduct z ≤ 1`.

The identity is the algebra `(p - 2) / (p - 1) = (p (p - 2) / (p - 1) ^ 2) ((p - 1) / p)`.
The lower bound compares `twinProduct z` with the product over all `n` from 3 to `M`, which
is `M / (2 (M - 1))`.
-/

@[expose] public noncomputable section

namespace LeanSieve.Chen

open Finset

/-- The product of `1 - 1 / (p - 1)` over the odd primes `p < z`. -/
def mainProduct (z : ℝ) : ℝ := ∏ p ∈ primesBetween 3 z, (1 - 1 / ((p : ℝ) - 1))

/-- The product of `1 - 1 / (p - 1) ^ 2` over the odd primes `p < z`: the partial product of
the twin prime constant. -/
def twinProduct (z : ℝ) : ℝ := ∏ p ∈ primesBetween 3 z, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The product of `1 - nu p` over the sieving primes is `mainProduct z`. -/
theorem prod_primeFactors_shiftedPrimeSieve (N : ℕ) (z : ℝ) (q : ℕ) (X : ℝ) :
    ∏ p ∈ (shiftedPrimeSieve N z q X).prodPrimes.primeFactors,
      (1 - (shiftedPrimeSieve N z q X).nu p) = mainProduct z := by
  rw [mainProduct, ← primeFactors_oddPrimorial]
  exact prod_congr rfl fun p hp => by rw [nu_shiftedPrimeSieve_of_mem_primeFactors N z q X hp]

/-- The algebra of one factor. -/
theorem one_sub_one_div_sub_one {x : ℝ} (hx : 3 ≤ x) :
    1 - 1 / (x - 1) = (1 - 1 / (x - 1) ^ 2) * (1 - 1 / x) := by
  have h1 : x - 1 ≠ 0 := by linarith
  have h0 : x ≠ 0 := by linarith
  field_simp
  ring

theorem three_le_of_mem_primesBetween {z : ℝ} {p : ℕ} (hp : p ∈ primesBetween 3 z) :
    (3 : ℝ) ≤ p := (mem_primesBetween.mp hp).2.1

/-- **The main term and the twin prime constant.** The product of `1 - 1 / (p - 1)` is the
product of `1 - 1 / (p - 1) ^ 2` times the product of `1 - 1 / p`. Each product is over the
odd primes `p < z`. -/
theorem mainProduct_eq (z : ℝ) :
    mainProduct z = twinProduct z * ∏ p ∈ primesBetween 3 z, (1 - 1 / (p : ℝ)) := by
  rw [mainProduct, twinProduct, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => one_sub_one_div_sub_one (three_le_of_mem_primesBetween hp)

/-- The primes below `z` are the prime 2 and the odd primes below `z`. -/
theorem primesBetween_two_eq {z : ℝ} (hz : 2 < z) :
    primesBetween 2 z = insert 2 (primesBetween 3 z) := by
  ext p
  rw [mem_insert, mem_primesBetween_three, mem_primesBetween]
  constructor
  · rintro ⟨hp, -, hpz⟩
    by_cases h2 : p = 2
    · exact .inl h2
    · exact .inr ⟨hp, h2, hpz⟩
  · rintro (rfl | ⟨hp, -, hpz⟩)
    · exact ⟨Nat.prime_two, by norm_num, by exact_mod_cast hz⟩
    · exact ⟨hp, by exact_mod_cast hp.two_le, hpz⟩

/-- For `2 < z`, the product of `1 - 1 / p` over the odd primes below `z` is twice the product
over all primes below `z`. -/
theorem prod_primesBetween_three_eq {z : ℝ} (hz : 2 < z) :
    ∏ p ∈ primesBetween 3 z, (1 - 1 / (p : ℝ)) =
      2 * ∏ p ∈ primesBetween 2 z, (1 - 1 / (p : ℝ)) := by
  have h2 : 2 ∉ primesBetween 3 z := fun h => by
    have := (mem_primesBetween_three.mp h).2.1
    exact this rfl
  have h : 1 - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [primesBetween_two_eq hz, prod_insert h2, h]
  ring

/-- For `2 < z`, `mainProduct z` is `2 * twinProduct z` times the product of `1 - 1 / p` over
all primes `p < z`. Mertens' third theorem gives the size of the last product. -/
theorem mainProduct_eq_two_mul {z : ℝ} (hz : 2 < z) :
    mainProduct z = 2 * twinProduct z * ∏ p ∈ primesBetween 2 z, (1 - 1 / (p : ℝ)) := by
  rw [mainProduct_eq, prod_primesBetween_three_eq hz]
  ring

theorem mainProduct_factor_pos {x : ℝ} (hx : 3 ≤ x) : 0 < 1 - 1 / (x - 1) := by
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem twinProduct_factor_pos {x : ℝ} (hx : 3 ≤ x) : 0 < 1 - 1 / (x - 1) ^ 2 := by
  rw [sub_pos, div_lt_one (by nlinarith)]
  nlinarith

theorem mainProduct_pos (z : ℝ) : 0 < mainProduct z :=
  prod_pos fun _ hp => mainProduct_factor_pos (three_le_of_mem_primesBetween hp)

theorem mainProduct_le_one (z : ℝ) : mainProduct z ≤ 1 := by
  refine prod_le_one₀ (fun p hp => (mainProduct_factor_pos (three_le_of_mem_primesBetween hp)).le)
    fun p hp => ?_
  have := three_le_of_mem_primesBetween hp
  have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
  linarith

theorem twinProduct_pos (z : ℝ) : 0 < twinProduct z :=
  prod_pos fun _ hp => twinProduct_factor_pos (three_le_of_mem_primesBetween hp)

theorem twinProduct_le_one (z : ℝ) : twinProduct z ≤ 1 := by
  refine prod_le_one₀ (fun p hp => (twinProduct_factor_pos (three_le_of_mem_primesBetween hp)).le)
    fun p hp => ?_
  have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  linarith

/-- The product of `1 - 1 / (n - 1) ^ 2` over all `n` from 3 to `M + 2` telescopes. -/
theorem prod_Ico_one_sub_inv_sq (M : ℕ) :
    ∏ n ∈ Ico 3 (M + 3), (1 - 1 / ((n : ℝ) - 1) ^ 2) = ((M : ℝ) + 2) / (2 * ((M : ℝ) + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
    have h3 : ((M + 3 : ℕ) : ℝ) - 1 = M + 2 := by
      push_cast
      ring
    rw [prod_Ico_succ_top (by omega), ih, h3]
    push_cast
    field_simp
    ring

/-- The partial products of the twin prime constant are above `1 / 2`. -/
theorem half_lt_twinProduct (z : ℝ) : 1 / 2 < twinProduct z := by
  set M := ⌈z⌉₊ with hM
  have hsub : primesBetween 3 z ⊆ Ico 3 (M + 3) := by
    intro p hp
    obtain ⟨-, h3, hpz⟩ := mem_primesBetween.mp hp
    have h3' : 3 ≤ p := by exact_mod_cast h3
    have := Nat.lt_ceil.mpr hpz
    exact mem_Ico.mpr ⟨h3', by omega⟩
  have hle : ∏ n ∈ Ico 3 (M + 3), (1 - 1 / ((n : ℝ) - 1) ^ 2) ≤ twinProduct z := by
    rw [twinProduct, ← prod_sdiff hsub]
    refine mul_le_of_le_one_left (twinProduct_pos z).le
      (prod_le_one₀ (fun n hn => ?_) fun n hn => ?_)
    · have : (3 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp (mem_sdiff.mp hn).1).1
      exact (twinProduct_factor_pos this).le
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
      linarith
  rw [prod_Ico_one_sub_inv_sq] at hle
  refine lt_of_lt_of_le ?_ hle
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [lt_div_iff₀ (by positivity)]
  linarith

end LeanSieve.Chen
