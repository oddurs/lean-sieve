/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Audit.Command
public import Challenge
public import LeanSieve

/-!
# Audit

One line for each proved statement. `lake test` builds this file.
-/

audit Challenge.BrunTitchmarshWithLevel by LeanSieve.brunTitchmarshWithLevel
audit Challenge.TwinPrimeCountBound by LeanSieve.twinPrimeCountBound
audit Challenge.BrunTheorem by LeanSieve.brunTheorem
audit Challenge.FundamentalLemma by LeanSieve.fundamentalLemma
audit Challenge.LinearSieveFunctions by LeanSieve.linearSieveFunctions
audit Challenge.LinearSieveMonotone by LeanSieve.linearSieveMonotone
audit Challenge.ChenWeightedInequality by LeanSieve.chenWeightedInequality
audit Challenge.ShiftedPrimeSieveExists by LeanSieve.shiftedPrimeSieveExists
audit Challenge.ChenConstantBound by LeanSieve.chenConstantBound
audit Challenge.ShiftedPrimeRemainderSum by LeanSieve.shiftedPrimeRemainderSum
audit Challenge.ExpIntegralLimit by LeanSieve.expIntegralLimit
audit Challenge.SievePartialSummation by LeanSieve.sievePartialSummation
audit Challenge.LinearSieveWeight by LeanSieve.linearSieveWeight
audit Challenge.LinearSieveIterates by LeanSieve.linearSieveIterates

-- Each definition has one check that fails under the most likely misstatement.
example : Challenge.IsTwinPrime 3 := by decide
example : ¬ Challenge.IsTwinPrime 7 := by decide
example : Challenge.twinPrimeCount 20 = 4 := by decide

-- `IsP2` holds for a prime, a square of a prime and a product of two distinct primes.
-- `IsP2` fails for 1 and for a product of three primes.
example : Challenge.IsP2 7 := .inl (by decide)
example : Challenge.IsP2 4 := .inr ⟨2, 2, by decide, by decide, rfl⟩
example : Challenge.IsP2 15 := .inr ⟨3, 5, by decide, by decide, rfl⟩
example : ¬ Challenge.IsP2 1 := by
  rintro (h | ⟨p, q, hp, hq, h⟩)
  · exact Nat.not_prime_one h
  · exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right h.symm)
example : ¬ Challenge.IsP2 8 := by
  rintro (h | ⟨p, q, hp, hq, h⟩)
  · exact absurd h (by decide)
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 3) ⟨q, h⟩)
    subst hp2
    exact absurd (show q = 4 by omega ▸ hq) (by decide)

-- `IsLinearSievePair` fixes `F` at 3 and `f` at 2, the ends of the two initial ranges.
example (F f : ℝ → ℝ) (h : Challenge.IsLinearSievePair F f) :
    F 3 = 2 * Real.exp Real.eulerMascheroniConstant / 3 ∧ f 2 = 0 :=
  ⟨h.2.2.1 3 (by norm_num) le_rfl, h.2.2.2.1 2 (by norm_num) le_rfl⟩
-- The equation for `f` has the shift `s - 1` and starts at 2: on `(2, 4]` the derivative of
-- `s * f s` is `2 * e ^ γ / (s - 1)`. The check fails when the shift or a range is wrong.
example (F f : ℝ → ℝ) (h : Challenge.IsLinearSievePair F f) (s : ℝ) (hs : 2 < s)
    (hs' : s ≤ 4) :
    HasDerivAt (fun u => u * f u) (2 * Real.exp Real.eulerMascheroniConstant / (s - 1)) s := by
  have := h.2.2.2.2.2 s hs
  rwa [h.2.2.1 (s - 1) (by linarith) (by linarith)] at this
-- A pair exists, so a statement about all pairs is not empty.
example : ∃ F f : ℝ → ℝ, Challenge.IsLinearSievePair F f := LeanSieve.LinearSieve.exists_pair

-- `shiftedSifted` includes `p = N` and a prime factor equal to `z`: `7 + 2 = 3 ^ 2`. The check
-- fails when a bound is strict.
example : 7 ∈ Challenge.shiftedSifted 7 3 3 := by
  refine ⟨le_rfl, by decide, by decide, fun r hr => ?_⟩
  have hr3 : r = 3 :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) Nat.prime_three).mp
      ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (n := 2)
        (Nat.dvd_of_mem_primeFactors hr))
  subst hr3
  norm_num
-- `shiftedSifted` omits `p = 2` for `z > 2`: the prime 2 divides `2 + 2`. It omits a `p` that
-- is not a prime, and a `p` with `q ∤ p + 2`.
example : 2 ∉ Challenge.shiftedSifted 7 3 1 := fun h => by
  have h2 := h.2.2.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩)
  norm_num at h2
example : 1 ∉ Challenge.shiftedSifted 7 3 1 := fun h => Nat.not_prime_one h.2.1
example : 5 ∉ Challenge.shiftedSifted 7 3 3 := fun h => absurd h.2.2.1 (by decide)

-- `shiftedTriples` includes `p = N`, `p₁ = z`, `p₂ = y` and `p₂ = p₃`: `73 + 2 = 3 * 5 * 5`.
example : 73 ∈ Challenge.shiftedTriples 73 3 5 :=
  ⟨le_rfl, by decide, 3, 5, 5, by decide, by decide, by decide, by norm_num,
    by norm_num, by norm_num, le_rfl, rfl⟩
-- `shiftedTriples` needs `y ≤ p₂`: `43 + 2 = 3 * 3 * 5`, and the second factor 3 is below 5.
example : 43 ∉ Challenge.shiftedTriples 43 3 5 := by
  rintro ⟨-, -, p₁, p₂, p₃, h₁, -, -, -, -, hy, h₂₃, h⟩
  have h₂ : 5 ≤ p₂ := by exact_mod_cast hy
  have hmul : 2 * 5 * 5 ≤ p₁ * p₂ * p₃ :=
    Nat.mul_le_mul (Nat.mul_le_mul h₁.two_le h₂) (h₂.trans h₂₃)
  omega
-- `shiftedTriples` needs `p₁ < y`: `173 + 2 = 5 * 5 * 7`, and the first factor 5 is not below 5.
example : 173 ∉ Challenge.shiftedTriples 173 5 5 := by
  rintro ⟨-, -, p₁, p₂, p₃, -, -, -, hz, hy, -⟩
  linarith

-- `shiftedSquares` includes `q = z` and omits `q = y`: `7 + 2 = 3 ^ 2`.
example : 7 ∈ Challenge.shiftedSquares 7 3 4 :=
  ⟨le_rfl, by decide, 3, by decide, by norm_num, by norm_num, by decide⟩
example : 7 ∉ Challenge.shiftedSquares 7 3 3 := by
  rintro ⟨-, -, q, -, hz, hy, -⟩
  linarith
-- `shiftedSquares` omits a square of a prime below `z`: `2 + 2 = 2 ^ 2`.
example : 2 ∉ Challenge.shiftedSquares 2 3 4 := by
  rintro ⟨-, -, q, -, hz, hy, hd⟩
  have h3 : 3 ≤ q := by exact_mod_cast hz
  have h4 : q < 4 := by exact_mod_cast hy
  obtain rfl : q = 3 := by omega
  omega
-- `shiftedSifted` tests the prime factors of `p + 2`, not of `p`: `7 + 2 = 3 ^ 2` and `3 < 5`.
example : 7 ∉ Challenge.shiftedSifted 7 5 1 := fun h => by
  have h3 := h.2.2.2 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩)
  norm_num at h3
-- `shiftedSquares` needs the square: `13 + 2 = 3 * 5`, and `3 ^ 2` does not divide 15.
example : 13 ∉ Challenge.shiftedSquares 13 3 4 := by
  rintro ⟨-, -, q, -, hz, hy, hd⟩
  have h3 : 3 ≤ q := by exact_mod_cast hz
  have h4 : q < 4 := by exact_mod_cast hy
  obtain rfl : q = 3 := by omega
  omega
-- `shiftedTriples` needs `z ≤ p₁`: `103 + 2 = 3 * 5 * 7`, and the factor 3 is below 5.
example : 103 ∉ Challenge.shiftedTriples 103 5 5 := by
  rintro ⟨-, -, p₁, p₂, p₃, -, -, -, hz, hy, -⟩
  linarith

-- `Nat.primeCounting N` counts the primes `p ≤ N`, as the count of `ShiftedPrimeRemainderSum`
-- does. The check fails for the count of the primes `p < N`.
example : Nat.primeCounting 5 = 3 := by decide

-- `sieveWeight` has one value on each of its three ranges. The checks fail when a range has
-- the formula of another range, and when the factor `3 / s` is absent above 3.
example : Challenge.sieveWeight 0 = Real.exp (-2) := by norm_num [Challenge.sieveWeight]
example : Challenge.sieveWeight (5 / 2) = Real.exp (-(5 / 2)) := by
  norm_num [Challenge.sieveWeight]
example : Challenge.sieveWeight 6 = Real.exp (-6) / 2 := by
  norm_num [Challenge.sieveWeight]
  ring

-- `sieveIterate 1`: `s * f_1 s = 3 - s` below 3, and `f_1` is zero above 3.
example : Challenge.sieveIterate 1 1 = 2 := by norm_num [Challenge.sieveIterate]
example : Challenge.sieveIterate 1 4 = 0 := by norm_num [Challenge.sieveIterate]
-- `s * f_n s` is constant below the cut. The cut is 2 for even `n` and 3 for odd `n`. The
-- checks fail when the two cuts are swapped.
example : Challenge.sieveIterate 2 1 = 2 * Challenge.sieveIterate 2 2 := by
  norm_num [Challenge.sieveIterate]
  ring
example : Challenge.sieveIterate 3 1 = 3 * Challenge.sieveIterate 3 3 := by
  have h : ¬ Even (1 + 2) := by decide
  norm_num [Challenge.sieveIterate, h]
  ring
-- The value `f_2 2 = (3 log 3 - 2) / 2`: the integral of `f_1 (t - 1) = 3 / (t - 1) - 1` over
-- `2 < t ≤ 4`. The check fails without the shift `t - 1`, without the division by `s`, and
-- when the integral starts at another point than `max s 2`.
example : Challenge.sieveIterate 2 2 = (3 * Real.log 3 - 2) / 2 := by
  have hcont : ContinuousOn (fun t : ℝ => 3 / (t - 1) - 1) (Set.Icc 2 4) :=
    (continuousOn_const.div (by fun_prop) fun t ht => by linarith [ht.1]).sub continuousOn_const
  have h : ∫ t in Set.Ioi (2 : ℝ), Challenge.sieveIterate 1 (t - 1) =
      ∫ t in (2 : ℝ)..4, (3 / (t - 1) - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← Set.Ioc_union_Ioi_eq_Ioi (show (2 : ℝ) ≤ 4 by norm_num)]
    have h0 : ∀ t ∈ Set.Ioi (4 : ℝ), Challenge.sieveIterate 1 (t - 1) = 0 := fun t ht => by
      have : (3 : ℝ) ≤ t - 1 := by linarith [Set.mem_Ioi.1 ht]
      simp [Challenge.sieveIterate, min_eq_right this]
    have h1 : ∀ t ∈ Set.Ioc (2 : ℝ) 4, Challenge.sieveIterate 1 (t - 1) = 3 / (t - 1) - 1 :=
      fun t ht => by
        have h3 : t - 1 ≤ 3 := by linarith [ht.2]
        have hp : t - 1 ≠ 0 := by linarith [ht.1]
        simp only [Challenge.sieveIterate, min_eq_left h3]
        field_simp
    have hi : MeasureTheory.IntegrableOn (fun t => Challenge.sieveIterate 1 (t - 1))
        (Set.Ioi (4 : ℝ)) :=
      MeasureTheory.integrableOn_zero.congr_fun (fun t ht => (h0 t ht).symm) measurableSet_Ioi
    have hc : MeasureTheory.IntegrableOn (fun t : ℝ => 3 / (t - 1) - 1) (Set.Ioc (2 : ℝ) 4) :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hc.congr_fun (fun t ht => (h1 t ht).symm) measurableSet_Ioc) hi,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h0,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h1]
    simp
  have h2 : ∫ t in (2 : ℝ)..4, (3 / (t - 1) - 1) = 3 * Real.log 3 - 2 := by
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) 4,
        HasDerivAt (fun t => 3 * Real.log (t - 1) - t) (3 / (t - 1) - 1) t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hp : t - 1 ≠ 0 := by linarith [ht.1]
      have h := ((((hasDerivAt_id t).sub_const 1).log hp).const_mul 3).sub (hasDerivAt_id t)
      exact h.congr_deriv (by simp [div_eq_mul_inv])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · norm_num
      ring
    · exact ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num)])
  rw [Challenge.sieveIterate]
  norm_num [h, h2]
