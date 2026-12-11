/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.TwinPrimes.Sieve

/-!
# A lower bound for the Selberg sum of the twin prime sieve

The Selberg sum of `twinSieve N z` is at least `(log z) ^ 2 / 64`. The proof bounds the sum
below by `∑ m ≤ √z, rootWeight m / m`, keeps the odd `m`, and compares with the square of
`∑ a ≤ z ^ (1 / 4), a odd, 1 / a`.
-/

@[expose] public section

namespace LeanSieve.TwinPrimes

open Finset BoundingSieve SelbergSieve Sieve
open scoped ArithmeticFunction ArithmeticFunction.omega ArithmeticFunction.Omega

theorem card_divisors_le_two_pow {n : ℕ} (hn : n ≠ 0) : #n.divisors ≤ 2 ^ Ω n := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p _ => Nat.lt_two_pow_self

theorem rootWeight_of_odd {n : ℕ} (hn : Odd n) : rootWeight n = 2 ^ Ω n := by
  have h2 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat
  rw [rootWeight_apply hn.pos.ne', h2, pow_zero, div_one]

/-- The odd terms carry at least half of a harmonic sum. -/
theorem sum_inv_le_two_mul_sum_odd (A : ℕ) :
    ∑ a ∈ Icc 1 A, (a : ℝ)⁻¹ ≤ 2 * ∑ a ∈ (Icc 1 A).filter Odd, (a : ℝ)⁻¹ := by
  have hE : ∑ a ∈ (Icc 1 A).filter (¬ Odd ·), (a : ℝ)⁻¹ ≤
      ∑ a ∈ (Icc 1 A).filter Odd, (a : ℝ)⁻¹ := by
    calc ∑ a ∈ (Icc 1 A).filter (¬ Odd ·), (a : ℝ)⁻¹
        ≤ ∑ a ∈ (Icc 1 A).filter (¬ Odd ·), ((a - 1 : ℕ) : ℝ)⁻¹ := by
          refine sum_le_sum fun a ha => ?_
          simp only [mem_filter, mem_Icc, Nat.not_odd_iff_even] at ha
          have h2 : 2 ≤ a := by
            rcases ha.2 with ⟨k, hk⟩
            omega
          have h1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
          exact inv_anti₀ h1 (by exact_mod_cast Nat.sub_le a 1)
      _ = ∑ b ∈ ((Icc 1 A).filter (¬ Odd ·)).image (fun a : ℕ => a - 1), (b : ℝ)⁻¹ := by
          rw [sum_image]
          intro a ha b hb h
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
          simp only at h
          omega
      _ ≤ ∑ a ∈ (Icc 1 A).filter Odd, (a : ℝ)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro b hb
          simp only [mem_image, mem_filter, mem_Icc, Nat.not_odd_iff_even] at hb
          obtain ⟨a, ⟨⟨h1, hA⟩, hev⟩, rfl⟩ := hb
          have h2 : 2 ≤ a := by
            rcases hev with ⟨k, hk⟩
            omega
          simp only [mem_filter, mem_Icc]
          exact ⟨⟨by omega, by omega⟩, Nat.Even.sub_odd h1 hev odd_one⟩
  rw [← sum_filter_add_sum_filter_not (Icc 1 A) Odd]
  linarith

/-- The square of the odd harmonic sum up to `A` is at most the sum of `rootWeight m / m` up to
`W`, when `A * A ≤ W`. -/
theorem sq_sum_odd_le {A W : ℕ} (h : A * A ≤ W) :
    (∑ a ∈ (Icc 1 A).filter Odd, (a : ℝ)⁻¹) ^ 2 ≤ ∑ m ∈ Icc 1 W, rootWeight m / m := by
  set O := (Icc 1 A).filter Odd with hO
  set T := (Icc 1 W).filter Odd with hT
  have hmaps : ∀ x ∈ O ×ˢ O, x.1 * x.2 ∈ T := by
    intro x hx
    simp only [hO, hT, mem_product, mem_filter, mem_Icc] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := hx
    exact ⟨⟨Nat.mul_pos h1 h4, (Nat.mul_le_mul h2 h5).trans h⟩, h3.mul h6⟩
  calc (∑ a ∈ O, (a : ℝ)⁻¹) ^ 2
      = ∑ x ∈ O ×ˢ O, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by rw [sq, sum_mul_sum, sum_product]
    _ = ∑ m ∈ T, ∑ x ∈ (O ×ˢ O).filter (fun x => x.1 * x.2 = m), (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ m ∈ T, rootWeight m / m := by
        refine sum_le_sum fun m hm => ?_
        simp only [hT, mem_filter, mem_Icc] at hm
        have hm0 : m ≠ 0 := by omega
        have hcard : #((O ×ˢ O).filter (fun x => x.1 * x.2 = m)) ≤ #m.divisors := by
          refine card_le_card_of_injOn Prod.fst ?_ ?_
          · intro x hx
            simp only [coe_filter, Set.mem_ofPred_eq] at hx
            simp only [mem_coe, Nat.mem_divisors]
            exact ⟨Dvd.intro _ hx.2, hm0⟩
          · intro x hx y hy hxy
            simp only [coe_filter, Set.mem_ofPred_eq, hO, mem_product, mem_filter, mem_Icc]
              at hx hy
            refine Prod.ext hxy ?_
            have : x.1 * x.2 = x.1 * y.2 := by rw [hx.2, hxy, hy.2]
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
        calc ∑ x ∈ (O ×ˢ O).filter (fun x => x.1 * x.2 = m), (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹
            = ∑ x ∈ (O ×ˢ O).filter (fun x => x.1 * x.2 = m), (m : ℝ)⁻¹ := by
              refine sum_congr rfl fun x hx => ?_
              simp only [mem_filter] at hx
              rw [← hx.2, Nat.cast_mul, mul_inv]
          _ = #((O ×ˢ O).filter (fun x => x.1 * x.2 = m)) * (m : ℝ)⁻¹ := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ Ω m * (m : ℝ)⁻¹ := by
              gcongr
              exact_mod_cast hcard.trans (card_divisors_le_two_pow hm0)
          _ = rootWeight m / m := by rw [rootWeight_of_odd hm.2, div_eq_mul_inv]
    _ ≤ ∑ m ∈ Icc 1 W, rootWeight m / m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
          div_nonneg (rootWeight_nonneg m) (Nat.cast_nonneg m)

/-- The Selberg sum of the twin prime sieve is at least `(log z) ^ 2 / 64`. -/
theorem selbergBoundingSum_ge (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    Real.log z ^ 2 / 64 ≤ (twinSieve N z hz).selbergBoundingSum := by
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hS := selbergBoundingSum_ge_sum_div (twinSieve N z hz)
    (fun p hp hpz => (prime_dvd_primorial_iff _ p hp).mpr (Nat.le_floor hpz))
    density_completelyMultiplicative density_nonneg
    (fun p hp _ => density_prime_lt_one hp)
  have hS' : ∑ m ∈ Icc 1 ⌊√z⌋₊, density m ≤ (twinSieve N z hz).selbergBoundingSum := hS
  have hq : (1 : ℝ) ≤ z ^ (1 / 4 : ℝ) := Real.one_le_rpow hz (by norm_num)
  have hAW : ⌊z ^ (1 / 4 : ℝ)⌋₊ * ⌊z ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊√z⌋₊ := by
    apply Nat.le_floor
    have hfl : (⌊z ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ z ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have : z ^ (1 / 4 : ℝ) * z ^ (1 / 4 : ℝ) = √z := by
      rw [← Real.rpow_add' hz0 (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    push_cast
    rw [← this]
    gcongr
  have hlog : Real.log z / 4 ≤ ∑ a ∈ Icc 1 ⌊z ^ (1 / 4 : ℝ)⌋₊, (a : ℝ)⁻¹ := by
    have := Aux.log_le_sum_inv _ hq
    rw [Real.log_rpow (by linarith)] at this
    linarith
  have hodd := sum_inv_le_two_mul_sum_odd ⌊z ^ (1 / 4 : ℝ)⌋₊
  have hlog0 : 0 ≤ Real.log z := Real.log_nonneg hz
  calc Real.log z ^ 2 / 64 = (Real.log z / 8) ^ 2 := by ring
    _ ≤ (∑ a ∈ (Icc 1 ⌊z ^ (1 / 4 : ℝ)⌋₊).filter Odd, (a : ℝ)⁻¹) ^ 2 := by
        gcongr
        linarith
    _ ≤ ∑ m ∈ Icc 1 ⌊√z⌋₊, rootWeight m / m := sq_sum_odd_le hAW
    _ = ∑ m ∈ Icc 1 ⌊√z⌋₊, density m := rfl
    _ ≤ _ := hS'

end LeanSieve.TwinPrimes
