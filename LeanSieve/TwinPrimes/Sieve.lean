/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.TwinPrimes.RootCount
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.SelbergBounds

/-!
# The Selberg sieve for twin primes

The sieve acts on the values `n * (n + 2)` for `n < N`. Its density at a squarefree `d` is
`rootCount d / d`. This file defines the sieve, bounds its remainder, and bounds the number of
twin primes by its sifted sum.
-/

@[expose] public section

namespace LeanSieve.TwinPrimes

open Finset BoundingSieve SelbergSieve Sieve
open scoped ArithmeticFunction ArithmeticFunction.omega ArithmeticFunction.Omega

/-- The completely multiplicative function with the value 1 at 2 and the value 2 at each odd
prime. It agrees with `rootCount` on squarefree numbers. -/
noncomputable def rootWeight : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else 2 ^ Ω n / 2 ^ n.factorization 2
  map_zero' := by simp

theorem rootWeight_apply {n : ℕ} (hn : n ≠ 0) :
    rootWeight n = 2 ^ Ω n / 2 ^ n.factorization 2 := by
  simp [rootWeight, hn]

theorem rootWeight_completelyMultiplicative : CompletelyMultiplicative rootWeight := by
  constructor
  · simp [rootWeight_apply]
  · intro a b
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [rootWeight_apply (mul_ne_zero ha hb), rootWeight_apply ha, rootWeight_apply hb,
      ArithmeticFunction.cardFactors_mul ha hb, Nat.factorization_mul ha hb]
    simp only [Finsupp.coe_add, Pi.add_apply, pow_add]
    field_simp

theorem rootWeight_nonneg (n : ℕ) : 0 ≤ rootWeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [rootWeight_apply hn]; positivity

theorem rootWeight_prime {p : ℕ} (hp : p.Prime) : rootWeight p = if p = 2 then 1 else 2 := by
  rw [rootWeight_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
    hp.factorization]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The density of the twin prime sieve: `rootWeight d / d`. -/
noncomputable def density : ArithmeticFunction ℝ := rootWeight.pdiv .id

theorem density_completelyMultiplicative : CompletelyMultiplicative density :=
  rootWeight_completelyMultiplicative.pdiv CompletelyMultiplicative.id

theorem density_nonneg (n : ℕ) : 0 ≤ density n := by
  simp only [density, ArithmeticFunction.pdiv_apply]
  exact div_nonneg (rootWeight_nonneg n) (Nat.cast_nonneg n)

theorem density_prime {p : ℕ} (hp : p.Prime) : density p = (if p = 2 then 1 else 2) / p := by
  simp [density, ArithmeticFunction.pdiv_apply, rootWeight_prime hp]

theorem density_prime_pos {p : ℕ} (hp : p.Prime) : 0 < density p := by
  rw [density_prime hp]
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

theorem density_prime_lt_one {p : ℕ} (hp : p.Prime) : density p < 1 := by
  rw [density_prime hp]
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [div_lt_one h0]
  split_ifs with h
  · exact_mod_cast hp.one_lt
  · have : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm h)
    exact_mod_cast this

/-- The Selberg sieve on the values `n * (n + 2)` for `n < N`, with the primes up to `z`. -/
noncomputable def twinSieve (N : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (range N).image fun n => n * (n + 2)
  prodPrimes := primorial ⌊z⌋₊
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := density
  nu_mult := density_completelyMultiplicative.isMultiplicative
  nu_pos_of_prime := fun _ hp _ => density_prime_pos hp
  nu_lt_one_of_prime := fun _ hp _ => density_prime_lt_one hp
  level := z
  one_le_level := hz

variable (N : ℕ) (z : ℝ) (hz : 1 ≤ z)

theorem value_injective : Function.Injective fun n : ℕ => n * (n + 2) := by
  intro a b h
  simp only at h
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h' | h' <;> nlinarith

theorem multSum_eq (d : ℕ) :
    multSum (s := (twinSieve N z hz).toBoundingSieve) d =
      Nat.count (fun n => d ∣ n * (n + 2)) N := by
  simp only [multSum, twinSieve]
  rw [sum_image fun a _ b _ h => value_injective h, Nat.count_eq_card_filter_range,
    card_eq_sum_ones, sum_filter]
  push_cast
  rfl

/-- On a divisor of the product of the sieving primes, the density is `rootCount d / d`. -/
theorem density_eq {d : ℕ} (hd : d ∣ (twinSieve N z hz).prodPrimes) :
    density d = rootCount d / d := by
  have hsq : Squarefree d := squarefree_of_dvd_prodPrimes hd
  have h := prod_primeFactors_nu (s := (twinSieve N z hz).toBoundingSieve) hd
  change ∏ p ∈ d.primeFactors, density p = density d at h
  rw [← h, rootCount_eq_prod hsq]
  have hd' : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [hd']
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [density_prime (Nat.prime_of_mem_primeFactors hp)]

theorem rootCount_le {d : ℕ} (hd : Squarefree d) : rootCount d ≤ 2 ^ ω d := by
  rw [rootCount_eq_prod hd, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ← prod_const]
  exact prod_le_prod fun p _ => by split_ifs <;> norm_num

theorem abs_rem_le {d : ℕ} (hd : d ∣ (twinSieve N z hz).prodPrimes) :
    |rem (s := (twinSieve N z hz).toBoundingSieve) d| ≤ 2 ^ ω d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hd
  have h := abs_count_sub_le d N hd0
  rw [rem, multSum_eq]
  change |(Nat.count (fun n => d ∣ n * (n + 2)) N : ℝ) - density d * N| ≤ _
  rw [density_eq N z hz hd, div_mul_eq_mul_div]
  refine h.trans ?_
  exact_mod_cast rootCount_le (squarefree_of_dvd_prodPrimes hd)

/-- The remainder sum of the twin prime sieve. -/
theorem rem_sum_le :
    ∑ d ∈ (twinSieve N z hz).prodPrimes.divisors,
        (if (d : ℝ) ≤ z then (3 : ℝ) ^ ω d *
          |rem (s := (twinSieve N z hz).toBoundingSieve) d| else 0)
      ≤ z * (1 + Real.log z) ^ 6 := by
  refine le_trans (sum_le_sum fun d hd => ?_)
    (Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h := 6) z hz
      (twinSieve N z hz).prodPrimes_squarefree)
  split_ifs
  · calc (3 : ℝ) ^ ω d * |rem (s := (twinSieve N z hz).toBoundingSieve) d|
        ≤ 3 ^ ω d * 2 ^ ω d := by
          gcongr
          exact abs_rem_le N z hz (Nat.dvd_of_mem_divisors hd)
      _ = ((6 : ℕ) : ℝ) ^ ω d := by rw [← mul_pow]; norm_num
  · exact le_rfl

end LeanSieve.TwinPrimes
