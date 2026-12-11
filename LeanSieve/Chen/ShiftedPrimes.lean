/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Weighted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.SelbergSieve

/-!
# The sieve for the shifted primes

Fix a natural number `N`. The set to sieve is `A = {p + 2 : p prime, p ≤ N}`. This file defines
a `BoundingSieve` of Mathlib for `A` and for the multiples of a number `q` in `A`.

* `shiftDensity`: the density. It is 0 at an even number and `1 / φ n` at an odd number `n`.
  At an odd prime `p` it is `1 / (p - 1)`: the proportion of the primes in the class `-2`
  modulo `p`.
* `oddPrimorial z`: the product of the odd primes below `z`.
* `shiftedPrimeCount N m`: the number of primes `p ≤ N` with `m ∣ p + 2`.
* `shiftedPrimeSieve N z q X`: the sieve. Its support is the set of the `p + 2` for the odd
  primes `p ≤ N` with `q ∣ p + 2`. Its total mass is the parameter `X`.

The main results:

* `rem_shiftedPrimeSieve`: for odd `d` coprime to `q`, the remainder at `d` is
  `shiftedPrimeCount N (q * d) - X / φ d`, minus 1 when `2 ≤ N` and `q * d = 1`.
* `rem_shiftedPrimeSieve_primeCounting`: with `X = π N / φ q` the remainder is the error of the
  primes in the class `-2` modulo `q * d`: `shiftedPrimeCount N (q * d) - π N / φ (q * d)`.
* `siftedSum_shiftedPrimeSieve`: for `2 < z` the sifted sum is `siftedCountDvd N z q`.
  With `q = 1` the sifted sum is `siftedCount N z`.

## Choices

The support omits `p = 2`. The number `2 + 2 = 4` is even, and each other member of `A` is odd.
For `2 < z` the count `siftedCount N z` does not count `p = 2`, so the sifted sum is equal to
that count with no boundary term. The cost is the boundary term in the remainder at
`q * d = 1`.

The total mass is a parameter, because the node that bounds the remainder sum must choose the
approximation to the number of primes. The Bombieri–Vinogradov theorem compares the count in a
class modulo `m` with `π N / φ m`. That comparison is the choice `X = π N / φ q`.

The sieving primes do not depend on `q`. Chen's argument uses a prime `q ≥ z`, and such a `q`
does not divide `oddPrimorial z`. When a prime below `z` divides `q`, the sifted sum and
`siftedCountDvd N z q` are both 0.

The sieve is the sieve of node C2 of `docs/blueprint.md`. The blueprint cites M. B. Nathanson,
*Additive Number Theory: The Classical Bases*, Chapter 10. The proofs in this file are
self-contained. They were not compared with that source line by line.
-/

@[expose] public noncomputable section

namespace LeanSieve.Chen

open Finset BoundingSieve
open scoped Nat

/-! ### The density -/

/-- The density of the sieve for the shifted primes: 0 at an even number and `1 / φ n` at an
odd number `n`. -/
def shiftDensity : ArithmeticFunction ℝ where
  toFun n := if Even n then 0 else (φ n : ℝ)⁻¹
  map_zero' := by simp

theorem shiftDensity_apply (n : ℕ) : shiftDensity n = if Even n then 0 else (φ n : ℝ)⁻¹ := rfl

theorem shiftDensity_of_odd {n : ℕ} (hn : Odd n) : shiftDensity n = (φ n : ℝ)⁻¹ := by
  simp [shiftDensity_apply, Nat.not_even_iff_odd.mpr hn]

theorem shiftDensity_of_even {n : ℕ} (hn : Even n) : shiftDensity n = 0 := by
  simp [shiftDensity_apply, hn]

theorem shiftDensity_isMultiplicative : shiftDensity.IsMultiplicative := by
  refine ⟨by simp [shiftDensity_apply], fun {m n} h => ?_⟩
  simp only [shiftDensity_apply, Nat.even_mul]
  by_cases hm : Even m <;> by_cases hn : Even n <;>
    simp [hm, hn, Nat.totient_mul h, mul_comm]

/-- The density at an odd prime `p` is `1 / (p - 1)`. -/
theorem shiftDensity_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    shiftDensity p = 1 / ((p : ℝ) - 1) := by
  rw [shiftDensity_of_odd (hp.odd_of_ne_two h2), Nat.totient_prime hp, Nat.cast_pred hp.pos,
    one_div]

theorem shiftDensity_prime_pos {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 0 < shiftDensity p := by
  rw [shiftDensity_prime hp h2]
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact one_div_pos.mpr (by linarith)

theorem shiftDensity_prime_lt_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : shiftDensity p < 1 := by
  rw [shiftDensity_prime hp h2]
  have : (3 : ℝ) ≤ p := by exact_mod_cast lt_of_le_of_ne hp.two_le (Ne.symm h2)
  rw [div_lt_one (by linarith)]
  linarith

/-! ### The sieving primes -/

/-- The product of the odd primes below `z`. -/
def oddPrimorial (z : ℝ) : ℕ := ∏ p ∈ primesBetween 3 z, p

theorem mem_primesBetween_three {z : ℝ} {p : ℕ} :
    p ∈ primesBetween 3 z ↔ p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := by
  rw [mem_primesBetween]
  refine ⟨fun ⟨hp, h3, hz⟩ => ⟨hp, ?_, hz⟩, fun ⟨hp, h2, hz⟩ => ⟨hp, ?_, hz⟩⟩
  · rintro rfl
    norm_num at h3
  · exact_mod_cast lt_of_le_of_ne hp.two_le (Ne.symm h2)

theorem primeFactors_oddPrimorial (z : ℝ) : (oddPrimorial z).primeFactors = primesBetween 3 z :=
  Nat.primeFactors_prod fun _ hp => (mem_primesBetween.mp hp).1

theorem squarefree_oddPrimorial (z : ℝ) : Squarefree (oddPrimorial z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
    fun _ hp => (mem_primesBetween.mp hp).1.prime.squarefree
  simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (mem_primesBetween.mp hp).1 (mem_primesBetween.mp hq).1).mpr hpq

/-- A prime divides `oddPrimorial z` exactly when it is odd and below `z`. -/
theorem prime_dvd_oddPrimorial {z : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ oddPrimorial z ↔ p ≠ 2 ∧ (p : ℝ) < z := by
  have h := primeFactors_oddPrimorial z
  have hmem : p ∈ (oddPrimorial z).primeFactors ↔ p ∣ oddPrimorial z := by
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1, fun h => ⟨hp, h, (squarefree_oddPrimorial z).ne_zero⟩⟩
  rw [← hmem, h, mem_primesBetween_three]
  tauto

theorem odd_oddPrimorial (z : ℝ) : Odd (oddPrimorial z) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, prime_dvd_oddPrimorial Nat.prime_two]
  simp

/-- An odd number is coprime to `oddPrimorial z` exactly when each of its prime factors is at
least `z`. -/
theorem coprime_oddPrimorial_iff {z : ℝ} {a : ℕ} (ha : Odd a) :
    Nat.Coprime (oddPrimorial z) a ↔ IsRough z a := by
  rw [oddPrimorial, Nat.coprime_prod_left_iff]
  constructor
  · intro h r hr hra
    by_contra hlt
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hra)
    have := h r (mem_primesBetween_three.mpr ⟨hr, hr2, lt_of_not_ge hlt⟩)
    exact (hr.coprime_iff_not_dvd.mp this) hra
  · intro h r hr
    obtain ⟨hrp, -, hrz⟩ := mem_primesBetween_three.mp hr
    exact hrp.coprime_iff_not_dvd.mpr fun hra => absurd (h r hrp hra) (not_le.mpr hrz)

/-! ### The counts in a residue class -/

open Classical in
/-- The number of primes `p ≤ N` with `m ∣ p + 2`: the primes up to `N` in the class `-2`
modulo `m`. -/
def shiftedPrimeCount (N m : ℕ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ m ∣ p + 2}

open Classical in
/-- The set of odd primes `p ≤ N` with `m ∣ p + 2`. -/
def oddShiftedPrimes (N m : ℕ) : Finset ℕ := {p ∈ range (N + 1) | p.Prime ∧ p ≠ 2 ∧ m ∣ p + 2}

/-- `m ∣ p + 2` says that `p` is in the class `-2` modulo `m`. -/
theorem dvd_add_two_iff (m p : ℕ) : m ∣ p + 2 ↔ (p : ZMod m) = -2 := by
  rw [← ZMod.natCast_eq_zero_iff, eq_neg_iff_add_eq_zero]
  push_cast
  rfl

/-- The count of the odd primes differs from the count of all primes by the prime 2. The
prime 2 is counted exactly when `2 ≤ N` and `m ∣ 4`. -/
theorem card_oddShiftedPrimes (N m : ℕ) :
    (#(oddShiftedPrimes N m) : ℝ) =
      shiftedPrimeCount N m - if 2 ≤ N ∧ m ∣ 4 then 1 else 0 := by
  classical
  have hsplit : {p ∈ range (N + 1) | p.Prime ∧ m ∣ p + 2} =
      oddShiftedPrimes N m ∪ {p ∈ ({2} : Finset ℕ) | 2 ≤ N ∧ m ∣ 4} := by
    ext p
    simp only [oddShiftedPrimes, mem_union, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hN, hp, hm⟩
      by_cases h2 : p = 2
      · subst h2
        exact .inr ⟨rfl, by omega, hm⟩
      · exact .inl ⟨hN, hp, h2, hm⟩
    · rintro (⟨hN, hp, -, hm⟩ | ⟨rfl, hN, hm⟩)
      · exact ⟨hN, hp, hm⟩
      · exact ⟨by omega, Nat.prime_two, hm⟩
  have hdisj : Disjoint (oddShiftedPrimes N m) {p ∈ ({2} : Finset ℕ) | 2 ≤ N ∧ m ∣ 4} := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [oddShiftedPrimes, mem_filter, mem_singleton] at hp hp'
    exact hp.2.2.1 hp'.1
  rw [shiftedPrimeCount, hsplit, card_union_of_disjoint hdisj, filter_singleton]
  split_ifs <;> simp

/-- For an odd `m ≠ 1`, each prime `p` with `m ∣ p + 2` is odd. -/
theorem card_oddShiftedPrimes_of_odd (N : ℕ) {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) :
    #(oddShiftedPrimes N m) = shiftedPrimeCount N m := by
  have h4 : ¬m ∣ 4 := fun h => h1 <| by
    have h := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hm)
      (show m ∣ 2 * 2 from h))
    have := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hm)
      (show m ∣ 2 * 1 from h)
    exact Nat.dvd_one.mp this
  have := card_oddShiftedPrimes N m
  simp only [h4, and_false, ↓reduceIte, sub_zero] at this
  exact_mod_cast this

/-! ### The sieve -/

/-- The sieve for the shifted primes. The support is the set of the `p + 2` for the odd primes
`p ≤ N` with `q ∣ p + 2`. The sieving primes are the odd primes below `z`. The density is
`shiftDensity`, and the total mass is `X`. -/
def shiftedPrimeSieve (N : ℕ) (z : ℝ) (q : ℕ) (X : ℝ) : BoundingSieve where
  support := (oddShiftedPrimes N q).image (· + 2)
  prodPrimes := oddPrimorial z
  prodPrimes_squarefree := squarefree_oddPrimorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := shiftDensity
  nu_mult := shiftDensity_isMultiplicative
  nu_pos_of_prime := fun _ hp h =>
    shiftDensity_prime_pos hp ((prime_dvd_oddPrimorial hp).mp h).1
  nu_lt_one_of_prime := fun _ hp h =>
    shiftDensity_prime_lt_one hp ((prime_dvd_oddPrimorial hp).mp h).1

variable (N : ℕ) (z : ℝ) (q : ℕ) (X : ℝ)

@[simp]
theorem shiftedPrimeSieve_prodPrimes : (shiftedPrimeSieve N z q X).prodPrimes = oddPrimorial z :=
  rfl

@[simp]
theorem shiftedPrimeSieve_nu : (shiftedPrimeSieve N z q X).nu = shiftDensity := rfl

@[simp]
theorem shiftedPrimeSieve_totalMass : (shiftedPrimeSieve N z q X).totalMass = X := rfl

/-- Each sieving prime is below `z`. This is a hypothesis of `Challenge.LinearSieve`. -/
theorem lt_of_mem_primeFactors_shiftedPrimeSieve {p : ℕ}
    (hp : p ∈ (shiftedPrimeSieve N z q X).prodPrimes.primeFactors) : (p : ℝ) < z := by
  rw [shiftedPrimeSieve_prodPrimes, primeFactors_oddPrimorial] at hp
  exact (mem_primesBetween_three.mp hp).2.2

/-- The density at a sieving prime `p` is `1 / (p - 1)`. -/
theorem nu_shiftedPrimeSieve_of_mem_primeFactors {p : ℕ}
    (hp : p ∈ (shiftedPrimeSieve N z q X).prodPrimes.primeFactors) :
    (shiftedPrimeSieve N z q X).nu p = 1 / ((p : ℝ) - 1) := by
  rw [shiftedPrimeSieve_prodPrimes, primeFactors_oddPrimorial] at hp
  obtain ⟨hpp, h2, -⟩ := mem_primesBetween_three.mp hp
  exact shiftDensity_prime hpp h2

/-- A sum over the support is a sum over the odd primes. -/
theorem sum_support_shiftedPrimeSieve (f : ℕ → ℝ) :
    ∑ n ∈ (shiftedPrimeSieve N z q X).support, f n = ∑ p ∈ oddShiftedPrimes N q, f (p + 2) :=
  sum_image fun _ _ _ _ h => Nat.add_right_cancel h

/-- The number of members of the support that `d` divides. -/
theorem multSum_shiftedPrimeSieve (d : ℕ) :
    (shiftedPrimeSieve N z q X).multSum d = #(oddShiftedPrimes N (Nat.lcm q d)) := by
  classical
  rw [multSum, sum_support_shiftedPrimeSieve]
  change ∑ p ∈ oddShiftedPrimes N q, (if d ∣ p + 2 then (1 : ℝ) else 0) = _
  rw [sum_boole]
  congr 2
  ext p
  simp only [oddShiftedPrimes, mem_filter, Nat.lcm_dvd_iff]
  tauto

/-- **The remainder of the sieve for the shifted primes**, in general form. The count is the
count of all primes `p ≤ N` with `lcm q d ∣ p + 2`. The second term removes the prime 2. -/
theorem rem_shiftedPrimeSieve_lcm (d : ℕ) :
    (shiftedPrimeSieve N z q X).rem d =
      shiftedPrimeCount N (Nat.lcm q d) - (if 2 ≤ N ∧ Nat.lcm q d ∣ 4 then 1 else 0) -
        shiftDensity d * X := by
  rw [rem, multSum_shiftedPrimeSieve, card_oddShiftedPrimes]
  rfl

/-- **The remainder of the sieve for the shifted primes.** Let `d` be odd and coprime to `q`.
The remainder at `d` is the number of primes `p ≤ N` with `q * d ∣ p + 2`, minus `X / φ d`.
When `2 ≤ N` and `q * d ∣ 4`, the prime 2 is not in the support and the remainder is smaller
by 1. -/
theorem rem_shiftedPrimeSieve {d : ℕ} (hd : Odd d) (hqd : Nat.Coprime q d) :
    (shiftedPrimeSieve N z q X).rem d =
      shiftedPrimeCount N (q * d) - (if 2 ≤ N ∧ q * d ∣ 4 then 1 else 0) - X / φ d := by
  rw [rem_shiftedPrimeSieve_lcm, hqd.lcm_eq_mul, shiftDensity_of_odd hd, inv_mul_eq_div]

/-- The remainder for an odd `q * d ≠ 1` has no boundary term. -/
theorem rem_shiftedPrimeSieve_of_odd {d : ℕ} (hq : Odd q) (hd : Odd d) (hqd : Nat.Coprime q d)
    (h1 : q * d ≠ 1) :
    (shiftedPrimeSieve N z q X).rem d = shiftedPrimeCount N (q * d) - X / φ d := by
  rw [rem, multSum_shiftedPrimeSieve, hqd.lcm_eq_mul,
    card_oddShiftedPrimes_of_odd N (hq.mul hd) h1]
  change _ - shiftDensity d * X = _
  rw [shiftDensity_of_odd hd, inv_mul_eq_div]

/-- With the total mass `π N / φ q`, the remainder at `d` is the error of the primes in the
class `-2` modulo `q * d`. Here `Nat.primeCounting N` is the number of primes `p ≤ N`. -/
theorem rem_shiftedPrimeSieve_primeCounting {d : ℕ} (hq : Odd q) (hd : Odd d)
    (hqd : Nat.Coprime q d) (h1 : q * d ≠ 1) :
    (shiftedPrimeSieve N z q (Nat.primeCounting N / φ q)).rem d =
      shiftedPrimeCount N (q * d) - Nat.primeCounting N / φ (q * d) := by
  rw [rem_shiftedPrimeSieve_of_odd N z q _ hq hd hqd h1, Nat.totient_mul hqd, Nat.cast_mul,
    div_div]

/-- The remainder at 1 of the sieve with `q = 1`. With `X = π N` and `2 ≤ N` it is `-1`. -/
theorem rem_shiftedPrimeSieve_one :
    (shiftedPrimeSieve N z 1 X).rem 1 =
      Nat.primeCounting N - (if 2 ≤ N then 1 else 0) - X := by
  classical
  have hcount : shiftedPrimeCount N 1 = Nat.primeCounting N := by
    rw [shiftedPrimeCount, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    simp
  rw [rem_shiftedPrimeSieve N z 1 X odd_one (Nat.coprime_one_left 1), mul_one, hcount]
  simp

/-! ### The sifted sum -/

/-- **The sifted sum is `siftedCountDvd`.** For `2 < z`, the sifted sum of the sieve is the
number of primes `p ≤ N` such that `q ∣ p + 2` and each prime factor of `p + 2` is at least
`z`. -/
theorem siftedSum_shiftedPrimeSieve {z : ℝ} (hz : 2 < z) :
    (shiftedPrimeSieve N z q X).siftedSum = siftedCountDvd N z q := by
  classical
  rw [siftedSum, sum_support_shiftedPrimeSieve]
  change ∑ p ∈ oddShiftedPrimes N q,
    (if Nat.Coprime (oddPrimorial z) (p + 2) then (1 : ℝ) else 0) = _
  rw [sum_boole, siftedCountDvd]
  congr 2
  ext p
  simp only [oddShiftedPrimes, mem_filter]
  constructor
  · rintro ⟨⟨hN, hp, h2, hq⟩, hco⟩
    have hodd : Odd (p + 2) := (hp.odd_of_ne_two h2).add_even even_two
    exact ⟨hN, hp, hq, (coprime_oddPrimorial_iff hodd).mp hco⟩
  · rintro ⟨hN, hp, hq, hrough⟩
    have h2 : p ≠ 2 := by
      rintro rfl
      have := hrough 2 Nat.prime_two (by norm_num)
      norm_num at this
      linarith
    have hodd : Odd (p + 2) := (hp.odd_of_ne_two h2).add_even even_two
    exact ⟨⟨hN, hp, h2, hq⟩, (coprime_oddPrimorial_iff hodd).mpr hrough⟩

/-- `siftedCount` is the case `q = 1` of `siftedCountDvd`. -/
theorem siftedCountDvd_one (N : ℕ) (z : ℝ) : siftedCountDvd N z 1 = siftedCount N z := by
  rw [siftedCountDvd, siftedCount]
  congr 1
  ext p
  simp

/-- **The sifted sum is `siftedCount`.** For `2 < z`, the sifted sum of the sieve with `q = 1`
is the number of primes `p ≤ N` such that each prime factor of `p + 2` is at least `z`. -/
theorem siftedSum_shiftedPrimeSieve_one {z : ℝ} (hz : 2 < z) :
    (shiftedPrimeSieve N z 1 X).siftedSum = siftedCount N z := by
  rw [siftedSum_shiftedPrimeSieve N 1 X hz, siftedCountDvd_one]

end LeanSieve.Chen
