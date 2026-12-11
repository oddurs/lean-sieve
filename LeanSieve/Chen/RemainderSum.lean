/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.ShiftedPrimes
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov

/-!
# The remainder sum of the sieve for the shifted primes

This file bounds the remainder sum of `shiftedPrimeSieve N z 1 (π N)` to the level
`√N / (log N) ^ B`. It is node C3 of `docs/blueprint.md`.

The input is the Bombieri–Vinogradov theorem of the formal-papers project,
`Chebyshev.exists_bombieri_vinogradov_psiIntMod`, in `vendor/formal-papers`. That theorem
bounds the sum over the moduli `q ≤ Q` of `Chebyshev.maxPsiModErrorInterval x q`. That number
is the maximum over the classes `a` coprime to `q`, and the supremum over `2 ≤ y ≤ x`, of
`|ψ(y; q, a) - y / φ q|`.

The main results:

* `abs_sum_prime_le`: partial summation. If each sum of `w p * log p` over the primes `p ≤ n`
  has absolute value at most `M` for `2 ≤ n ≤ N`, then the sum of `w p` over the primes
  `p ≤ N` has absolute value at most `2 * M`.
* `abs_shiftedPrimeCount_sub_le`: for odd `d`, the error
  `|shiftedPrimeCount N d - π N / φ d|` is at most twice the sum of the `ψ` error of the
  modulus `d`, the `ψ` error of the modulus 1 divided by `φ d`, and `4 * √N * log N`.
* `exists_sum_abs_shiftedPrimeCount_sub_le`: the Bombieri–Vinogradov theorem for the primes
  `p ≤ N` with `d ∣ p + 2`, over the odd `d ≤ √N / (log N) ^ B`.
* `exists_sum_abs_rem_shiftedPrimeSieve_le`: the same bound for the sum of `|rem d|` over the
  divisors `d ≤ D` of the sieving product. The sum has the form of `Challenge.LinearSieve`.
* `exists_sum_primesBetween_sum_abs_rem_le`: the same bound for the sieves
  `shiftedPrimeSieve N z q (π N / φ q)`, summed over the primes `z ≤ q < y`, each to the level
  `D / q`.

## The argument

The comparison term is `π N / φ d`, not `li N / φ d`. So the proof compares the class `-2`
modulo `d` with the class 0 modulo 1, which is all primes. The weight
`w p = [d ∣ p + 2] - 1 / φ d` has the sum `shiftedPrimeCount N d - π N / φ d` over the primes
`p ≤ N`. Its sum with the factor `log p` is `θ(n; d, -2) - θ(n) / φ d`. The two terms `n / φ d`
cancel. The passage from `ψ` to `θ` costs `2 * √N * log N` for each modulus. That is
`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log` of Mathlib.

The partial summation is `sum_mul_eq_sub_sub_integral_mul` of Mathlib with the function
`1 / log`. The integral of `1 / (t (log t) ^ 2)` over `[2, N]` is `1 / log 2 - 1 / log N`, so
the two terms of the partial summation have the sum `M / log 2 ≤ 2 * M`.

The sum over `d` of the error of the modulus 1 has the factor `∑ 1 / φ d ≤ 24 * log N`. That
is `Nat.sum_Icc_inv_totient_le` of formal-papers. So the proof uses the theorem with the
exponent `A + 1`.

The formal-papers project proves a transfer from `ψ` to the count of primes in
`PaperLib/NumberTheory/ArithmeticFunction/ProgressionPrimeCount.lean`, with the comparison
term `li y / φ q`. That file is not in `vendor/`, because it imports 310 more files. The
proof here follows the same plan: the passage to `θ`, then partial summation.

The sum over the primes `q` needs no weight. A divisor `d` of the sieving product has prime
factors below `z` only. So a modulus `m ≤ D` is `q * d` for at most one prime `q ≥ z` and one
`d`, and the double sum is a part of the sum over the odd moduli `m ≤ D`.

## Limits

The theorems need `3 ≤ N`, so that `1 ≤ log N`. The remainder at `d = 1` is `-1`, because
the support of the sieve omits the prime 2. The last theorem pays for it with the constant
`A ^ A`.
-/

public section

namespace LeanSieve.Chen

open Finset Real MeasureTheory
open scoped Nat

/-! ### Partial summation over the primes -/

/-- The integral of `1 / (t (log t) ^ 2)` over `(2, b]`. -/
theorem integral_inv_mul_log_sq {b : ℝ} (hb : 2 ≤ b) :
    ∫ t in Set.Ioc 2 b, (t * log t ^ 2)⁻¹ = (log 2)⁻¹ - (log b)⁻¹ := by
  rw [← intervalIntegral.integral_of_le hb]
  have hcont : ContinuousOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (Set.uIcc 2 b) := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.mul ((continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0 (pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne'))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun u : ℝ => -(log u)⁻¹) (t * log t ^ 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact (hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- **Partial summation over the primes.** If the sum of `w p * log p` over the primes `p ≤ n`
has absolute value at most `M` for each `2 ≤ n ≤ N`, then the sum of `w p` over the primes
`p ≤ N` has absolute value at most `2 * M`. -/
theorem abs_sum_prime_le (w : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : ∀ n ∈ Icc 2 N, |∑ p ∈ Ioc 0 n with p.Prime, w p * log p| ≤ M) :
    |∑ p ∈ Ioc 0 N with p.Prime, w p| ≤ 2 * M := by
  let c : ℕ → ℝ := fun k => if k.Prime then w k * log k else 0
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hT : ∀ n : ℕ, ∑ k ∈ Icc 0 n, c k = ∑ p ∈ Ioc 0 n with p.Prime, w p * log p := fun n => by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), hc0, zero_add, sum_filter]
  have hterm : ∀ k : ℕ, (log k)⁻¹ * c k = if k.Prime then w k else 0 := fun k => by
    by_cases hk : k.Prime
    · have hlog : log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp only [c, hk, ↓reduceIte]
      field_simp
    · simp [c, hk]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 2 (mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) N, DifferentiableAt ℝ (fun u : ℝ => (log u)⁻¹) t := by
    intro t ht
    exact (differentiableAt_log (by linarith [ht.1])).inv (log_pos (by linarith [ht.1])).ne'
  have hcont : ContinuousOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.mul ((continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0 (pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne'))).continuousWithinAt
  have hint : IntegrableOn (deriv fun u : ℝ => (log u)⁻¹) (Set.Icc (2 : ℝ) N) := by
    rw [deriv_inv_log]
    refine (hcont.neg.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    simp only [Pi.neg_apply]
    field_simp
  have habel := sum_mul_eq_sub_sub_integral_mul c (f := fun u : ℝ => (log u)⁻¹) zero_le_two hN'
    hdiff hint
  rw [Nat.floor_natCast, Nat.floor_ofNat] at habel
  have hsum2 : ∑ k ∈ Icc 0 2, c k = c 2 := by
    rw [show (Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [hc0, hc1]
  have hsplit : ∑ p ∈ Ioc 0 N with p.Prime, w p =
      (log 2)⁻¹ * c 2 + ∑ k ∈ Ioc 2 N, (log (k : ℝ))⁻¹ * c k := by
    rw [sum_filter]
    simp_rw [← hterm]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le 2) hN,
      show (Ioc 0 2 : Finset ℕ) = {1, 2} by decide]
    simp [hc1]
  have hI : |∫ t in Set.Ioc (2 : ℝ) N,
      deriv (fun u : ℝ => (log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k| ≤
      M * ((log 2)⁻¹ - (log (N : ℝ))⁻¹) := by
    rw [← integral_inv_mul_log_sq hN', ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul M)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : 0 < log t := log_pos (by linarith [ht.1])
    have hfl : ⌊t⌋₊ ∈ Icc 2 N :=
      mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast ht.1.le), Nat.floor_le_of_le ht.2⟩
    have hd : -t⁻¹ / log t ^ 2 = -(t * log t ^ 2)⁻¹ := by field_simp
    have hpos : 0 < (t * log t ^ 2)⁻¹ := inv_pos.mpr (mul_pos (by linarith [ht.1]) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, deriv_inv_log_apply, hT, hd, abs_neg, abs_of_pos hpos,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hfl) hpos.le
  have h1 : |(log (N : ℝ))⁻¹ * ∑ p ∈ Ioc 0 N with p.Prime, w p * log p| ≤
      (log (N : ℝ))⁻¹ * M := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlogN)]
    exact mul_le_mul_of_nonneg_left (hM N (mem_Icc.mpr ⟨hN, le_rfl⟩)) (inv_pos.mpr hlogN).le
  have hlog2 : (log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (log_pos one_lt_two) two_pos]
    linarith [log_two_gt_d9]
  rw [hsplit, habel, hsum2, hT]
  have h2 := abs_sub ((log (N : ℝ))⁻¹ * ∑ p ∈ Ioc 0 N with p.Prime, w p * log p)
    (∫ t in Set.Ioc (2 : ℝ) N, deriv (fun u : ℝ => (log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
  have h3 := mul_le_mul_of_nonneg_left hlog2 hM0
  rw [show (log 2)⁻¹ * c 2 + ((log (N : ℝ))⁻¹ * ∑ p ∈ Ioc 0 N with p.Prime, w p * log p -
      (log 2)⁻¹ * c 2 -
      ∫ t in Set.Ioc (2 : ℝ) N, deriv (fun u : ℝ => (log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      (log (N : ℝ))⁻¹ * ∑ p ∈ Ioc 0 N with p.Prime, w p * log p -
      ∫ t in Set.Ioc (2 : ℝ) N, deriv (fun u : ℝ => (log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k by ring]
  linarith

/-! ### The classes modulo `d` -/

/-- `p` is in the class `-2` modulo `d` exactly when `d ∣ p + 2`. -/
theorem modEq_neg_two_iff (d p : ℕ) : (p : ℤ) ≡ -2 [ZMOD d] ↔ d ∣ p + 2 := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
  exact_mod_cast Iff.rfl

/-- The sum of `[m ∣ p + 2]` over the primes `p ≤ N` is `shiftedPrimeCount N m`. -/
theorem sum_prime_ite_dvd (N m : ℕ) :
    ∑ p ∈ Ioc 0 N with p.Prime, (if m ∣ p + 2 then (1 : ℝ) else 0) = shiftedPrimeCount N m := by
  classical
  rw [sum_boole, shiftedPrimeCount]
  congr 2
  ext p
  simp only [mem_filter, mem_Ioc, mem_range]
  exact ⟨fun ⟨⟨⟨_, h⟩, hp⟩, hm⟩ => ⟨by omega, hp, hm⟩,
    fun ⟨h, hp, hm⟩ => ⟨⟨⟨hp.pos, by omega⟩, hp⟩, hm⟩⟩

/-- `shiftedPrimeCount N 1` is the number of primes `p ≤ N`. -/
theorem shiftedPrimeCount_one (N : ℕ) : shiftedPrimeCount N 1 = Nat.primeCounting N := by
  classical
  rw [shiftedPrimeCount, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  simp

/-- The sum of `([d ∣ p + 2] - c) * log p` over the primes `p ≤ n` is
`θ(n; d, -2) - c * θ(n; 1, 0)`. -/
theorem sum_prime_weight_mul_log (d n : ℕ) (c : ℝ) :
    ∑ p ∈ Ioc 0 n with p.Prime, ((if d ∣ p + 2 then (1 : ℝ) else 0) - c) * log p =
      Chebyshev.thetaIntMod n d (-2) - c * Chebyshev.thetaIntMod n 1 0 := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def, Nat.floor_natCast, sum_filter,
    sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h1 : (p : ℤ) ≡ 0 [ZMOD 1] := Int.modEq_one
  by_cases hp : p.Prime <;> by_cases hd : d ∣ p + 2 <;> simp [hp, hd, h1, modEq_neg_two_iff]
  ring

/-- The passage from `ψ` to `θ` in a class: for `2 ≤ t ≤ x` and `a` coprime to `q`,
`|θ(t; q, a) - t / φ q|` is at most the `ψ` error of the modulus `q` plus `2 * √x * log x`. -/
theorem abs_thetaIntMod_sub_le {x t : ℝ} (ht : 2 ≤ t) (htx : t ≤ x) {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (ha : IsCoprime a (q : ℤ)) :
    |Chebyshev.thetaIntMod t q a - t / (φ q : ℝ)| ≤
      Chebyshev.maxPsiModErrorInterval x q + 2 * √x * log x := by
  have hψ := Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval ht htx hq ha
  have h0 : 0 ≤ Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a :=
    sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod t q a)
  have h1 : Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a ≤ 2 * √x * log x :=
    ((Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta t q a).trans
      ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt htx) zero_le_two)
        (log_le_log (by linarith) htx) (log_nonneg (by linarith)) (by positivity))
  have h2 := abs_sub (Chebyshev.psiIntMod t q a - t / (φ q : ℝ))
    (Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a)
  rw [sub_sub_sub_cancel_left, abs_of_nonneg h0] at h2
  linarith

/-- **The error of the primes in the class `-2` modulo an odd `d`.** The comparison term is
`π N / φ d`. The bound has the `ψ` error of the modulus `d` and the `ψ` error of the modulus
1. -/
theorem abs_shiftedPrimeCount_sub_le {N d : ℕ} (hN : 2 ≤ N) (hd : Odd d) :
    |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| ≤
      2 * (Chebyshev.maxPsiModErrorInterval N d + 2 * √N * log N +
        (φ d : ℝ)⁻¹ * (Chebyshev.maxPsiModErrorInterval N 1 + 2 * √N * log N)) := by
  have hd1 : 1 ≤ d := hd.pos
  have hsum : ∑ p ∈ Ioc 0 N with p.Prime, ((if d ∣ p + 2 then (1 : ℝ) else 0) - (φ d : ℝ)⁻¹) =
      shiftedPrimeCount N d - Nat.primeCounting N / φ d := by
    rw [sum_sub_distrib, sum_prime_ite_dvd, sum_const, nsmul_eq_mul, ← shiftedPrimeCount_one,
      ← sum_prime_ite_dvd N 1]
    simp [div_eq_mul_inv]
  rw [← hsum]
  refine abs_sum_prime_le _ hN fun n hn => ?_
  obtain ⟨hn2, hnN⟩ := mem_Icc.mp hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hcop : IsCoprime (-2 : ℤ) (d : ℤ) := by
    simpa using (Nat.coprime_two_left.mpr hd).isCoprime.neg_left
  have hcop1 : IsCoprime (0 : ℤ) ((1 : ℕ) : ℤ) := by
    rw [Nat.cast_one]
    exact isCoprime_one_right
  have hA := abs_thetaIntMod_sub_le hn2' hnN' hd1 hcop
  have hB := abs_thetaIntMod_sub_le hn2' hnN' le_rfl hcop1
  rw [Nat.totient_one, Nat.cast_one, div_one] at hB
  have hφ : 0 < (φ d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hd1)
  rw [sum_prime_weight_mul_log]
  have h := abs_sub (Chebyshev.thetaIntMod n d (-2) - n / (φ d : ℝ))
    ((φ d : ℝ)⁻¹ * (Chebyshev.thetaIntMod n 1 0 - n))
  rw [abs_mul, abs_of_pos hφ] at h
  have hB' := mul_le_mul_of_nonneg_left hB hφ.le
  rw [show Chebyshev.thetaIntMod n d (-2) - (φ d : ℝ)⁻¹ * Chebyshev.thetaIntMod n 1 0 =
      Chebyshev.thetaIntMod n d (-2) - n / (φ d : ℝ) -
        (φ d : ℝ)⁻¹ * (Chebyshev.thetaIntMod n 1 0 - n) by ring]
  linarith

/-! ### The Bombieri–Vinogradov theorem for the shifted primes -/

/-- **The Bombieri–Vinogradov theorem for the class `-2`.** For each `A > 0` there are `B` and
`C` such that, for `3 ≤ N` and `Q ≤ √N / (log N) ^ B`, the sum over the odd `d ≤ Q` of
`|shiftedPrimeCount N d - π N / φ d|` is at most `C * N / (log N) ^ A`. -/
theorem exists_sum_abs_shiftedPrimeCount_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ Q : ℝ,
      Q ≤ √N / (log N) ^ B →
      ∑ d ∈ Icc 1 ⌊Q⌋₊ with Odd d, |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| ≤
        C * N / (log N) ^ A := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hBV⟩ :=
    Chebyshev.exists_bombieri_vinogradov_psiIntMod (A + 1) (by linarith)
  refine ⟨max B₀ (A + 1), lt_max_of_lt_left hB₀, 50 * C₀ + 8, by positivity,
    fun N hN Q hQ => ?_⟩
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have hL0 : 0 < log (N : ℝ) := by linarith
  set L : ℝ := log (N : ℝ) with hL
  set P : ℝ := L ^ A with hP
  have hP0 : 0 < P := rpow_pos_of_pos hL0 A
  have hPL : L ^ (A + 1) = P * L := rpow_add_one hL0.ne' A
  have hPL0 : 0 < P * L := mul_pos hP0 hL0
  have hPL1 : 1 ≤ P * L := one_le_mul_of_one_le_of_one_le (one_le_rpow hL1 hA.le) hL1
  have hLB₀ : L ^ B₀ ≤ L ^ max B₀ (A + 1) := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLB : P * L ≤ L ^ max B₀ (A + 1) :=
    hPL ▸ rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hQ₀ : Q ≤ √N / L ^ B₀ :=
    hQ.trans (div_le_div_of_nonneg_left (sqrt_nonneg _) (rpow_pos_of_pos hL0 _) hLB₀)
  have hQ₁ : Q ≤ √N / (P * L) :=
    hQ.trans (div_le_div_of_nonneg_left (sqrt_nonneg _) hPL0 hLB)
  have hS := hBV N (by linarith) Q hQ₀
  rw [hPL] at hS
  set K : ℕ := ⌊Q⌋₊ with hK
  set E : ℕ → ℝ := fun q => Chebyshev.maxPsiModErrorInterval N q with hE
  set S : ℝ := ∑ q ∈ Icc 1 K, E q with hSdef
  have hE0 : ∀ q, 0 ≤ E q := fun q => Chebyshev.maxPsiModErrorInterval_nonneg _ _
  have hS0 : 0 ≤ S := sum_nonneg fun q _ => hE0 q
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · rw [hK0, show (Icc 1 0 : Finset ℕ) = ∅ by decide, filter_empty, sum_empty]
    positivity
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mp hK1
  have hKQ : (K : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hsqrt : √(N : ℝ) ≤ N := by
    rw [sqrt_le_left hx0]
    nlinarith
  have hKN : (K : ℝ) ≤ N := by
    exact hKQ.trans (hQ₁.trans ((div_le_self (sqrt_nonneg _) hPL1).trans hsqrt))
  set R : ℝ := 2 * √N * L with hR
  have hR0 : 0 ≤ R := by positivity
  have hE1 : E 1 ≤ S := single_le_sum (f := E) (fun q _ => hE0 q) (mem_Icc.mpr ⟨le_rfl, hK1⟩)
  set Φ : ℝ := ∑ d ∈ Icc 1 K, (φ d : ℝ)⁻¹ with hΦdef
  have hΦ0 : 0 ≤ Φ := sum_nonneg fun d _ => by positivity
  have hΦ : Φ ≤ 24 * L := by
    have h := Nat.sum_Icc_inv_totient_le K
    have hlogK : log (K : ℝ) ≤ L := log_le_log (by exact_mod_cast hK1) hKN
    linarith
  have hS1 : S ≤ C₀ * N / P :=
    hS.trans (div_le_div_of_nonneg_left (by positivity) hP0 (by nlinarith))
  have hSL : S * L ≤ C₀ * N / P := by
    calc S * L ≤ C₀ * N / (P * L) * L := mul_le_mul_of_nonneg_right hS hL0.le
      _ = C₀ * N / P := by field_simp
  have hKR : K * R ≤ 2 * (N / P) := by
    calc K * R ≤ √N / (P * L) * R := mul_le_mul_of_nonneg_right (hKQ.trans hQ₁) hR0
      _ = 2 * (√N * √N) / P := by
        rw [hR]
        field_simp
      _ = 2 * (N / P) := by rw [mul_self_sqrt hx0, mul_div_assoc]
  have hterm : ∀ d ∈ Icc 1 K, Odd d →
      |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| ≤
        2 * (E d + 2 * R + (φ d : ℝ)⁻¹ * E 1) := by
    intro d hd hodd
    have h := abs_shiftedPrimeCount_sub_le (N := N) (by omega) hodd
    have hφ1 : (φ d : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1)
    have hφR := mul_le_mul_of_nonneg_right hφ1 hR0
    have hφ0 : 0 ≤ (φ d : ℝ)⁻¹ := by positivity
    simp only [hE, hR, hL] at *
    nlinarith
  have hsum : ∑ d ∈ Icc 1 K, 2 * (E d + 2 * R + (φ d : ℝ)⁻¹ * E 1) =
      2 * S + 4 * (K * R) + 2 * (E 1 * Φ) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, ← sum_mul,
      nsmul_eq_mul, add_tsub_cancel_right]
    ring
  have hEΦ : E 1 * Φ ≤ 24 * (C₀ * N / P) := by
    calc E 1 * Φ ≤ S * (24 * L) := mul_le_mul hE1 hΦ hΦ0 hS0
      _ = 24 * (S * L) := by ring
      _ ≤ 24 * (C₀ * N / P) := by linarith
  calc ∑ d ∈ Icc 1 K with Odd d, |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d|
      ≤ ∑ d ∈ Icc 1 K with Odd d, 2 * (E d + 2 * R + (φ d : ℝ)⁻¹ * E 1) :=
        sum_le_sum fun d hd => hterm d (mem_filter.mp hd).1 (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ Icc 1 K, 2 * (E d + 2 * R + (φ d : ℝ)⁻¹ * E 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => by
          have := hE0 d
          have := hE0 1
          positivity
    _ = 2 * S + 4 * (K * R) + 2 * (E 1 * Φ) := hsum
    _ ≤ (50 * C₀ + 8) * N / P := by
        rw [show (50 * C₀ + 8) * N / P = 50 * (C₀ * N / P) + 8 * (N / P) by ring]
        linarith

/-! ### The remainder sum of the sieve -/

/-- `1 ≤ A ^ A * x / (log x) ^ A` for `1 < x`. -/
theorem one_le_rpow_mul_div_log_rpow {A x : ℝ} (hA : 0 < A) (hx : 1 < x) :
    1 ≤ A ^ A * x / log x ^ A := by
  have hL : 0 < log x := log_pos hx
  have h := log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (inv_pos.mpr hA)
  rw [div_inv_eq_mul, mul_comm] at h
  have h2 : log x ^ A ≤ (A * x ^ A⁻¹) ^ A := rpow_le_rpow hL.le h hA.le
  rw [mul_rpow hA.le (by positivity), ← rpow_mul (by linarith), inv_mul_cancel₀ hA.ne',
    rpow_one] at h2
  rwa [one_le_div (rpow_pos_of_pos hL A)]

/-- **The remainder sum of the sieve for the shifted primes.** For each `A > 0` there are `B`
and `C` such that, for `3 ≤ N` and `D ≤ √N / (log N) ^ B`, the sum of `|rem d|` over the
divisors `d ≤ D` of the sieving product is at most `C * N / (log N) ^ A`. The sieve is
`shiftedPrimeSieve N z 1 (π N)`, for each `z`. The sum is the remainder sum of
`Challenge.LinearSieve`. -/
theorem exists_sum_abs_rem_shiftedPrimeSieve_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ z D : ℝ,
      D ≤ √N / (log N) ^ B →
      ∑ d ∈ (shiftedPrimeSieve N z 1 (Nat.primeCounting N)).prodPrimes.divisors.filter
          (fun d : ℕ => (d : ℝ) ≤ D),
        |(shiftedPrimeSieve N z 1 (Nat.primeCounting N)).rem d| ≤ C * N / (log N) ^ A := by
  obtain ⟨B, hB, C, hC, h⟩ := exists_sum_abs_shiftedPrimeCount_sub_le A hA
  refine ⟨B, hB, C + A ^ A, by positivity, fun N hN z D hD => ?_⟩
  have hx : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hone := one_le_rpow_mul_div_log_rpow hA hx
  have hodd : ∀ d ∈ (oddPrimorial z).divisors, Odd d := fun d hd =>
    (odd_oddPrimorial z).of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  have hterm : ∀ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
      |(shiftedPrimeSieve N z 1 (Nat.primeCounting N)).rem d| ≤
        |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| + if d = 1 then 1 else 0 := by
    intro d hd
    by_cases h1 : d = 1
    · subst h1
      rw [rem_shiftedPrimeSieve_one]
      simp only [↓reduceIte]
      have : |(Nat.primeCounting N : ℝ) - (if 2 ≤ N then 1 else 0) - Nat.primeCounting N| ≤ 1 := by
        split_ifs <;> simp
      linarith [abs_nonneg ((shiftedPrimeCount N 1 : ℝ) - Nat.primeCounting N / φ 1)]
    · rw [rem_shiftedPrimeSieve_of_odd N z 1 _ odd_one (hodd d (mem_filter.mp hd).1)
        (Nat.coprime_one_left d) (by simpa using h1), one_mul]
      simp [h1]
  have hsub : (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D) ⊆
      {d ∈ Icc 1 ⌊D⌋₊ | Odd d} := fun d hd => by
    obtain ⟨hdP, hdD⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, Nat.le_floor hdD⟩,
      hodd d hdP⟩
  rw [shiftedPrimeSieve_prodPrimes]
  calc ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(shiftedPrimeSieve N z 1 (Nat.primeCounting N)).rem d|
      ≤ ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
          (|(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| +
            if d = 1 then 1 else 0) := sum_le_sum hterm
    _ = ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
          |(shiftedPrimeCount N d : ℝ) - Nat.primeCounting N / φ d| +
        ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
          (if d = 1 then (1 : ℝ) else 0) := sum_add_distrib
    _ ≤ C * N / log (N : ℝ) ^ A + 1 := by
        refine add_le_add ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
          (h N hN D hD)) ?_
        rw [sum_ite_eq']
        split_ifs <;> norm_num
    _ ≤ (C + A ^ A) * N / log (N : ℝ) ^ A := by
        rw [show (C + A ^ A) * N / log (N : ℝ) ^ A =
          C * N / log (N : ℝ) ^ A + A ^ A * N / log (N : ℝ) ^ A by ring]
        linarith

/-! ### The remainder sums of the sieves with a prime `q` -/

/-- **The remainder sums of the sieves for the multiples of a prime `q`, summed over `q`.**
For each `A > 0` there are `B` and `C` such that, for `3 ≤ N`, `2 < z` and
`D ≤ √N / (log N) ^ B`, the sum over the primes `z ≤ q < y` of the remainder sum of
`shiftedPrimeSieve N z q (π N / φ q)` to the level `D / q` is at most `C * N / (log N) ^ A`.

The remainder of the sieve with `q` at `d` is the error of the modulus `q * d`. Each prime
factor of `d` is below `z ≤ q`, so `q` is the largest prime factor of `q * d`. So each modulus
`m ≤ D` is `q * d` for at most one pair, and the double sum is at most the sum over the odd
moduli `m ≤ D`. -/
theorem exists_sum_primesBetween_sum_abs_rem_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ z y D : ℝ, 2 < z →
      D ≤ √N / (log N) ^ B →
      ∑ q ∈ primesBetween z y,
        ∑ d ∈ (shiftedPrimeSieve N z q (Nat.primeCounting N / φ q)).prodPrimes.divisors.filter
            (fun d : ℕ => (d : ℝ) ≤ D / q),
          |(shiftedPrimeSieve N z q (Nat.primeCounting N / φ q)).rem d| ≤
        C * N / (log N) ^ A := by
  obtain ⟨B, hB, C, hC, h⟩ := exists_sum_abs_shiftedPrimeCount_sub_le A hA
  refine ⟨B, hB, C, hC, fun N hN z y D hz hD => ?_⟩
  simp only [shiftedPrimeSieve_prodPrimes]
  set f : ℕ → ℝ := fun m => |(shiftedPrimeCount N m : ℝ) - Nat.primeCounting N / φ m| with hf
  set T : ℕ → Finset ℕ := fun q =>
    (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D / q) with hT
  have hq : ∀ q ∈ primesBetween z y, q.Prime ∧ Odd q ∧ ¬q ∣ oddPrimorial z := by
    intro q hq
    obtain ⟨hp, hzq, -⟩ := mem_primesBetween.mp hq
    have h2 : q ≠ 2 := by
      rintro rfl
      norm_num at hzq
      linarith
    exact ⟨hp, hp.odd_of_ne_two h2, fun hdvd =>
      absurd ((prime_dvd_oddPrimorial hp).mp hdvd).2 (not_lt.mpr hzq)⟩
  have hterm : ∀ q ∈ primesBetween z y, ∀ d ∈ T q,
      |(shiftedPrimeSieve N z q (Nat.primeCounting N / φ q)).rem d| = f (q * d) := by
    intro q hq' d hd
    obtain ⟨hp, hodd, hndvd⟩ := hq q hq'
    have hdP := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have hcop : Nat.Coprime q d := hp.coprime_iff_not_dvd.mpr fun h => hndvd (h.trans hdP)
    rw [rem_shiftedPrimeSieve_primeCounting N z q hodd ((odd_oddPrimorial z).of_dvd_nat hdP)
      hcop fun h => hp.one_lt.ne' (Nat.dvd_one.mp (Dvd.intro d h))]
  have hdisj : (↑(primesBetween z y) : Set ℕ).PairwiseDisjoint
      fun q => (T q).image (q * ·) := by
    intro q hq' q' hq'' hne
    rw [Function.onFun, disjoint_left]
    intro m hm hm'
    obtain ⟨d, -, rfl⟩ := mem_image.mp hm
    obtain ⟨d', hd', heq⟩ := mem_image.mp hm'
    have hdvd : q ∣ q' * d' := heq ▸ dvd_mul_right q d
    rcases (hq q hq').1.dvd_mul.mp hdvd with h1 | h1
    · exact hne ((Nat.prime_dvd_prime_iff_eq (hq q hq').1 (hq q' hq'').1).mp h1)
    · exact (hq q hq').2.2 (h1.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hd').1))
  have hsub : ((primesBetween z y).biUnion fun q => (T q).image (q * ·)) ⊆
      {m ∈ Icc 1 ⌊D⌋₊ | Odd m} := by
    intro m hm
    obtain ⟨q, hq', hm⟩ := mem_biUnion.mp hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    obtain ⟨hdP, hdD⟩ := mem_filter.mp hd
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (hq q hq').1.pos
    have hle : ((q * d : ℕ) : ℝ) ≤ D := by
      rw [le_div_iff₀ hqpos] at hdD
      push_cast
      linarith
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos (hq q hq').1.pos (Nat.pos_of_mem_divisors hdP), Nat.le_floor hle⟩,
      (hq q hq').2.1.mul ((odd_oddPrimorial z).of_dvd_nat (Nat.dvd_of_mem_divisors hdP))⟩
  calc ∑ q ∈ primesBetween z y, ∑ d ∈ T q,
        |(shiftedPrimeSieve N z q (Nat.primeCounting N / φ q)).rem d|
      = ∑ q ∈ primesBetween z y, ∑ d ∈ T q, f (q * d) :=
        sum_congr rfl fun q hq' => sum_congr rfl fun d hd => hterm q hq' d hd
    _ = ∑ q ∈ primesBetween z y, ∑ m ∈ (T q).image (q * ·), f m :=
        sum_congr rfl fun q hq' =>
          (sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (hq q hq').1.pos hab).symm
    _ = ∑ m ∈ (primesBetween z y).biUnion fun q => (T q).image (q * ·), f m :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ Icc 1 ⌊D⌋₊ with Odd m, f m :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ C * N / log (N : ℝ) ^ A := h N hN D hD

end LeanSieve.Chen
