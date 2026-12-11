/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Dimension
public import LeanSieve.Chen.WeightedExtended

/-!
# The switching step: the sieve for the products of three primes

Chen's weighted inequality has the count `T = tripleCount N z y`: the primes `p ≤ N` with
`p + 2 = p₁ * p₂ * p₃` and `z ≤ p₁ < y ≤ p₂ ≤ p₃`. The variant with `y = N ^ (3 / 10)` has the
count `tripleCount3 N y` also: `y ≤ p₁ ≤ p₂ ≤ p₃`. The switching step bounds such a count from
above. It sieves the numbers `p₁ * p₂ * p₃ - 2` for primes. This file defines that sieve as a
`BoundingSieve` of Mathlib and proves the parts of the step that need no estimate for primes
in progressions. It is the start of node C6 of `docs/blueprint.md`.

## The sieve

Fix a finite set `M` of positive numbers. The sequence is the family of the numbers
`m * k - 2` for `m ∈ M` and `k` prime with `m * k ≤ N + 2`. A number `n` occurs once for each
such pair, so the weight of `n` is `switchWeight M n`. The sieving primes are the odd primes
below `u`. The density is `shiftDensity`, the density of the sieve for the shifted primes,
and the total mass is a parameter `X`.

For the count `T` the set is `M = pairProducts N z y y`: the products `p₁ * p₂` with
`z ≤ p₁ < y ≤ p₂` and `p₁ * p₂ ^ 2 ≤ N + 2`. The prime `k` is `p₃`. The sequence has the pairs
with `k < p₂` also. They cost nothing in an upper bound, and the two factors `m` and `k` then
have no common condition except `m * k ≤ N + 2`. That is the form of the sequence in Section 10
of J. Wu, *Chen's double sieve, Goldbach's conjecture and the twin prime problem*,
arXiv:0705.1652, step 4 of the proof of Theorems 2 and 5. For the count `tripleCount3` the set
is `pairProducts N y (N + 3) y`.

## Main results

* `multSum_switchedSieve`, `rem_switchedSieve`: for odd `d`, the remainder at `d` is
  `productCount N M d - X / φ d`. Here `productCount N M d` is the number of pairs `(m, k)`
  with `m ∈ M`, `k` prime, `m * k ≤ N + 2` and `m * k ≡ 2 [MOD d]`.
* `productCount_one`: `productCount N M 1` is the sum of `π ((N + 2) / m)` over `m ∈ M`.
* `switchedSieve_dimension_one`: the sieve has dimension 1, in the form of
  `Challenge.LinearSieve`.
* `card_le_siftedSum_switchedSieve_add`, `tripleCount_le_siftedSum_add`,
  `tripleCount3_le_siftedSum_add`: the count is at most the sifted sum plus `u`.
* `mainProduct_mul_log_le`: `mainProduct u * log u ≤ mainProduct z * log z + C / log z` for
  `2 < z ≤ u`.
* `tripleCount_le_of_linearSieve`, `tripleCount3_le_of_linearSieve`: if
  `Challenge.LinearSieve` holds and the remainder sum to level `D` is at most `E`, then for
  `2 < z ≤ u ≤ D ≤ u ^ 3` the count is at most
  `X * (2 * exp γ / log D * (mainProduct z * log z + C / log z) + C * (log D) ^ (-1 / 6))
    + E + u`.

## The size of the bound

`LeanSieve/Chen/Constant.lean` writes each main term as a multiple of `X_A * mainProduct z`,
where `X_A` is the mass of the sieve for the shifted primes and `z = N ^ (1 / 8)`. With
`log D = (1 / 2 - ε) * log N` the factor `2 * exp γ * log z / log D` is
`exp γ / 2 / (1 - 2 * ε)`. So the bound is `exp γ / 2 / (1 - 2 * ε) * (X / X_A)` times
`X_A * mainProduct z`, and `X / X_A` tends to the integral `c` of `Constant.lean` when `X` is
the number of the pairs. The bound does not depend on the sieving level `u` in the range
`D ^ (1 / 3) ≤ u ≤ D`, because `F s = 2 * exp γ / s` for `s ≤ 3`.

This file does not bound the remainder sum, and it does not compute `X`. The remainder sum
needs a mean value theorem for the products `m * k`. See nodes C10 to C17 of
`docs/blueprint.md`.

## Sources

The step follows Section 8 of M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit
version of Chen's theorem and the linear sieve*, arXiv:2207.09452 (the upper bound for
`S(B, P(y))`), and step 4 of Section 10 of the text of Wu. The first text splits the range of
`p₁` into short intervals and sieves each part. This file uses one sieve with the weight
`switchWeight`, as the second text does. The proofs in this file were written for this
project.
-/

@[expose] public noncomputable section

namespace LeanSieve.Chen

open Finset BoundingSieve Real
open scoped Nat

/-! ### The products of two primes -/

open Classical in
/-- The products `p₁ * p₂` of two primes with `a ≤ p₁ < b`, `y ≤ p₂`, `p₁ ≤ p₂` and
`p₁ * p₂ ^ 2 ≤ N + 2`. -/
def pairProducts (N : ℕ) (a b y : ℝ) : Finset ℕ :=
  ((primesBetween a b ×ˢ range (N + 3)).filter fun p : ℕ × ℕ =>
    p.2.Prime ∧ y ≤ p.2 ∧ p.1 ≤ p.2 ∧ p.1 * p.2 ^ 2 ≤ N + 2).image fun p => p.1 * p.2

theorem mem_pairProducts {N : ℕ} {a b y : ℝ} {m : ℕ} :
    m ∈ pairProducts N a b y ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ a ≤ p₁ ∧ (p₁ : ℝ) < b ∧
      y ≤ p₂ ∧ p₁ ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ N + 2 ∧ m = p₁ * p₂ := by
  simp only [pairProducts, mem_image, mem_filter, mem_product, mem_primesBetween, mem_range,
    Prod.exists]
  constructor
  · rintro ⟨p₁, p₂, ⟨⟨⟨h₁, ha, hb⟩, -⟩, h₂, hy, hle, hN⟩, rfl⟩
    exact ⟨p₁, p₂, h₁, h₂, ha, hb, hy, hle, hN, rfl⟩
  · rintro ⟨p₁, p₂, h₁, h₂, ha, hb, hy, hle, hN, rfl⟩
    have h : p₂ ≤ p₁ * p₂ ^ 2 :=
      Nat.le_mul_of_pos_left _ h₁.pos |>.trans' (Nat.le_self_pow two_ne_zero p₂)
    exact ⟨p₁, p₂, ⟨⟨⟨h₁, ha, hb⟩, by omega⟩, h₂, hy, hle, hN⟩, rfl⟩

/-- A product of two primes is not zero. -/
theorem zero_notMem_pairProducts (N : ℕ) (a b y : ℝ) : 0 ∉ pairProducts N a b y := by
  rw [mem_pairProducts]
  rintro ⟨p₁, p₂, h₁, h₂, -, -, -, -, -, h⟩
  exact (Nat.mul_pos h₁.pos h₂.pos).ne h

/-! ### The weight and the count in a residue class -/

open Classical in
/-- The number of `m ∈ M` such that `n + 2 = m * k` for a prime `k`. -/
def switchWeight (M : Finset ℕ) (n : ℕ) : ℕ := #{m ∈ M | m ∣ n + 2 ∧ ((n + 2) / m).Prime}

open Classical in
/-- The number of pairs `(m, k)` with `m ∈ M`, `k` prime, `m * k ≤ N + 2` and
`m * k ≡ 2 [MOD d]`. -/
def productCount (N : ℕ) (M : Finset ℕ) (d : ℕ) : ℕ :=
  ∑ m ∈ M, #{k ∈ range (N + 3) | k.Prime ∧ m * k ≤ N + 2 ∧ m * k ≡ 2 [MOD d]}

/-- For a fixed `m > 0`, the numbers `n ≤ N` with `d ∣ n` and `n + 2 = m * k` for a prime `k`
correspond to the primes `k` with `m * k ≤ N + 2` and `m * k ≡ 2 [MOD d]`. -/
theorem card_filter_dvd_eq (N d : ℕ) {m : ℕ} (hm : 0 < m) [DecidablePred fun n : ℕ =>
    d ∣ n ∧ m ∣ n + 2 ∧ ((n + 2) / m).Prime] [DecidablePred fun k : ℕ =>
    k.Prime ∧ m * k ≤ N + 2 ∧ m * k ≡ 2 [MOD d]] :
    #{n ∈ range (N + 1) | d ∣ n ∧ m ∣ n + 2 ∧ ((n + 2) / m).Prime} =
      #{k ∈ range (N + 3) | k.Prime ∧ m * k ≤ N + 2 ∧ m * k ≡ 2 [MOD d]} := by
  refine card_nbij' (fun n => (n + 2) / m) (fun k => m * k - 2) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨hN, hd, hmn, hp⟩ := hn
    have hdiv := Nat.div_le_self (n + 2) m
    rw [Nat.mul_div_cancel' hmn]
    exact ⟨by omega, hp, by omega,
      ((Nat.modEq_iff_dvd' (Nat.le_add_left 2 n)).mpr (by simpa using hd)).symm⟩
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk ⊢
    obtain ⟨-, hp, hN, hd⟩ := hk
    have h2 : 2 ≤ m * k := by
      have := Nat.mul_le_mul hm hp.two_le
      omega
    have hadd : m * k - 2 + 2 = m * k := Nat.sub_add_cancel h2
    refine ⟨by omega, (Nat.modEq_iff_dvd' h2).mp hd.symm, ?_, ?_⟩
    · rw [hadd]
      exact dvd_mul_right m k
    · rwa [hadd, Nat.mul_div_cancel_left k hm]
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    simp [Nat.mul_div_cancel' hn.2.2.1]
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk
    have h2 : 2 ≤ m * k := by
      have := Nat.mul_le_mul hm hk.2.1.two_le
      omega
    change (m * k - 2 + 2) / m = k
    rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel_left k hm]

/-- With `d = 1` the count is the sum of `π ((N + 2) / m)` over `m ∈ M`. -/
theorem productCount_one (N : ℕ) {M : Finset ℕ} (h0 : 0 ∉ M) :
    productCount N M 1 = ∑ m ∈ M, Nat.primeCounting ((N + 2) / m) := by
  classical
  refine sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hm h0)
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [mem_filter, mem_range, Nat.modEq_one, and_true]
  have hdiv := Nat.div_le_self (N + 2) m
  have hiff : k ≤ (N + 2) / m ↔ m * k ≤ N + 2 := by
    rw [Nat.le_div_iff_mul_le hm0, mul_comm]
  constructor
  · rintro ⟨-, hp, hk⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hk, hp⟩
    exact ⟨by omega, hp, hiff.mp (by omega)⟩

/-! ### The sieve -/

/-- The sieve of the switching step. The sequence is the family of the numbers `m * k - 2` for
`m ∈ M` and `k` prime with `m * k ≤ N + 2`. The sieving primes are the odd primes below `u`.
The density is `shiftDensity`, and the total mass is `X`. -/
def switchedSieve (N : ℕ) (M : Finset ℕ) (u X : ℝ) : BoundingSieve where
  support := range (N + 1)
  prodPrimes := oddPrimorial u
  prodPrimes_squarefree := squarefree_oddPrimorial u
  weights := fun n => switchWeight M n
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := X
  nu := shiftDensity
  nu_mult := shiftDensity_isMultiplicative
  nu_pos_of_prime := fun _ hp h =>
    shiftDensity_prime_pos hp ((prime_dvd_oddPrimorial hp).mp h).1
  nu_lt_one_of_prime := fun _ hp h =>
    shiftDensity_prime_lt_one hp ((prime_dvd_oddPrimorial hp).mp h).1

variable (N : ℕ) (M : Finset ℕ) (u X : ℝ)

@[simp]
theorem switchedSieve_prodPrimes : (switchedSieve N M u X).prodPrimes = oddPrimorial u := rfl

@[simp]
theorem switchedSieve_nu : (switchedSieve N M u X).nu = shiftDensity := rfl

@[simp]
theorem switchedSieve_totalMass : (switchedSieve N M u X).totalMass = X := rfl

/-- The sum of the weights of the multiples of `d` is the count in the class 2 modulo `d`. -/
theorem multSum_switchedSieve {M : Finset ℕ} (h0 : 0 ∉ M) (d : ℕ) :
    (switchedSieve N M u X).multSum d = productCount N M d := by
  classical
  have hterm : ∀ n : ℕ, (if d ∣ n then ((switchWeight M n : ℕ) : ℝ) else 0) =
      ∑ m ∈ M, if d ∣ n ∧ m ∣ n + 2 ∧ ((n + 2) / m).Prime then (1 : ℝ) else 0 := fun n => by
    by_cases hd : d ∣ n
    · simp only [hd, ↓reduceIte, true_and, switchWeight, sum_boole]
    · simp [hd]
  rw [multSum]
  change ∑ n ∈ range (N + 1), (if d ∣ n then ((switchWeight M n : ℕ) : ℝ) else 0) = _
  simp_rw [hterm]
  rw [sum_comm, productCount, Nat.cast_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_boole, card_filter_dvd_eq N d (Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hm h0))]

/-- **The remainder of the sieve of the switching step.** For odd `d`, the remainder at `d` is
the number of pairs `(m, k)` with `m * k ≡ 2 [MOD d]`, minus `X / φ d`. -/
theorem rem_switchedSieve {M : Finset ℕ} (h0 : 0 ∉ M) {d : ℕ} (hd : Odd d) :
    (switchedSieve N M u X).rem d = productCount N M d - X / φ d := by
  rw [rem, multSum_switchedSieve N u X h0]
  change _ - shiftDensity d * X = _
  rw [shiftDensity_of_odd hd, inv_mul_eq_div]

/-- Each sieving prime is below `u`. This is a hypothesis of `Challenge.LinearSieve`. -/
theorem lt_of_mem_primeFactors_switchedSieve {p : ℕ}
    (hp : p ∈ (switchedSieve N M u X).prodPrimes.primeFactors) : (p : ℝ) < u :=
  lt_of_mem_primeFactors_shiftedPrimeSieve N u 1 X hp

/-- The product of `1 - nu p` over the sieving primes is `mainProduct u`. -/
theorem prod_primeFactors_switchedSieve :
    ∏ p ∈ (switchedSieve N M u X).prodPrimes.primeFactors,
      (1 - (switchedSieve N M u X).nu p) = mainProduct u :=
  prod_primeFactors_shiftedPrimeSieve N u 1 X

/-- **The sieve of the switching step has dimension 1**, in the form of the hypothesis of
`Challenge.LinearSieve`. The sieving primes and the density are those of the sieve for the
shifted primes. -/
theorem switchedSieve_dimension_one :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) (M : Finset ℕ) (u X w y : ℝ), 2 ≤ w → w ≤ y →
      ∏ p ∈ (switchedSieve N M u X).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
        (1 - (switchedSieve N M u X).nu p)⁻¹ ≤
      log y / log w * (1 + L / log w) := by
  obtain ⟨L, hL0, hL⟩ := shiftedPrimeSieve_dimension_one
  exact ⟨L, hL0, fun N _ u X w y hw hwy => hL N u 1 X w y hw hwy⟩

/-! ### The sifted sum bounds the count -/

/-- **The sifted sum bounds a count of primes.** Let `S` be a set of primes `p ≤ N` such that
`p + 2 = m * k` for some `m ∈ M` and some prime `k`. Then the number of members of `S` is at
most the sifted sum plus `u`. The term `u` is for the primes below `u`. -/
theorem card_le_siftedSum_switchedSieve_add {u : ℝ} (hu : 0 ≤ u) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p ≤ N ∧ p.Prime ∧ 1 ≤ switchWeight M p) :
    (#S : ℝ) ≤ (switchedSieve N M u X).siftedSum + u := by
  classical
  have hsmall : (#(S.filter (fun p : ℕ => ¬u ≤ (p : ℝ))) : ℝ) ≤ u := by
    have hsub : S.filter (fun p : ℕ => ¬u ≤ (p : ℝ)) ⊆ Ioo 0 ⌈u⌉₊ := fun p hp => by
      obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
      exact mem_Ioo.mpr ⟨(hS p hpS).2.1.pos, Nat.lt_ceil.mpr (not_le.mp hpu)⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ioo] at hcard
    have hceil := Nat.ceil_lt_add_one hu
    rcases Nat.eq_zero_or_pos ⌈u⌉₊ with h0 | hpos
    · have h : #(S.filter (fun p : ℕ => ¬u ≤ (p : ℝ))) = 0 := by omega
      rw [h]
      simpa using hu
    · have h : #(S.filter (fun p : ℕ => ¬u ≤ (p : ℝ))) + 1 ≤ ⌈u⌉₊ := by omega
      have h' : ((#(S.filter (fun p : ℕ => ¬u ≤ (p : ℝ))) + 1 : ℕ) : ℝ) ≤ ⌈u⌉₊ := by
        exact_mod_cast h
      push_cast at h'
      linarith
  have hlarge : (#(S.filter (fun p : ℕ => u ≤ (p : ℝ))) : ℝ) ≤
      (switchedSieve N M u X).siftedSum := by
    rw [siftedSum]
    change _ ≤ ∑ n ∈ range (N + 1),
      (if Nat.Coprime (oddPrimorial u) n then ((switchWeight M n : ℕ) : ℝ) else 0)
    have hsub : S.filter (fun p : ℕ => u ≤ (p : ℝ)) ⊆ range (N + 1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (hS p (mem_filter.mp hp).1).1)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity)
    rw [← nsmul_one, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
    obtain ⟨-, hprime, hw⟩ := hS p hpS
    have hco : Nat.Coprime (oddPrimorial u) p :=
      (hprime.coprime_iff_not_dvd.mpr fun hdvd =>
        absurd ((prime_dvd_oddPrimorial hprime).mp hdvd).2 (not_lt.mpr hpu)).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hco)]
    exact_mod_cast hw
  have hsplit := card_filter_add_card_filter_not (s := S) fun p : ℕ => u ≤ (p : ℝ)
  have : (#S : ℝ) = #(S.filter (fun p : ℕ => u ≤ (p : ℝ))) +
      #(S.filter (fun p : ℕ => ¬u ≤ (p : ℝ))) := by
    exact_mod_cast hsplit.symm
  linarith

/-- A number `p + 2 = p₁ * p₂ * p₃` of the class of `tripleCount` has a positive weight. -/
theorem one_le_switchWeight_of_isTriple {N : ℕ} {z y : ℝ} {p : ℕ} (hp : p ≤ N)
    (h : IsTriple z y (p + 2)) : 1 ≤ switchWeight (pairProducts N z y y) p := by
  classical
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, hz, hy₁, hy₂, h₂₃, heq⟩ := h
  have h₁₂ : p₁ ≤ p₂ := by exact_mod_cast (hy₁.trans_le hy₂).le
  have hle : p₁ * p₂ ^ 2 ≤ N + 2 := by
    have : p₁ * p₂ ^ 2 ≤ p₁ * p₂ * p₃ := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_left _ h₂₃
    omega
  refine card_pos.mpr ⟨p₁ * p₂, mem_filter.mpr
    ⟨mem_pairProducts.mpr ⟨p₁, p₂, h₁, h₂, hz, hy₁, hy₂, h₁₂, hle, rfl⟩, ?_, ?_⟩⟩
  · rw [heq]
    exact dvd_mul_right _ _
  · rwa [heq, Nat.mul_div_cancel_left p₃ (Nat.mul_pos h₁.pos h₂.pos)]

/-- A number `p + 2 = p₁ * p₂ * p₃` of the class of `tripleCount3` has a positive weight. -/
theorem one_le_switchWeight_of_isTriple3 {N : ℕ} {y : ℝ} {p : ℕ} (hp : p ≤ N)
    (h : IsTriple3 y (p + 2)) : 1 ≤ switchWeight (pairProducts N y (N + 3) y) p := by
  classical
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, hy₁, h₁₂, h₂₃, heq⟩ := h
  have hle : p₁ * p₂ ^ 2 ≤ N + 2 := by
    have : p₁ * p₂ ^ 2 ≤ p₁ * p₂ * p₃ := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_left _ h₂₃
    omega
  have hlt : (p₁ : ℝ) < N + 3 := by
    have h1 : p₁ ≤ p₁ * p₂ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos h₂.pos 2)
    have h2 : p₁ < N + 3 := by omega
    exact_mod_cast h2
  have hy₂ : y ≤ p₂ := hy₁.trans (by exact_mod_cast h₁₂)
  refine card_pos.mpr ⟨p₁ * p₂, mem_filter.mpr
    ⟨mem_pairProducts.mpr ⟨p₁, p₂, h₁, h₂, hy₁, hlt, hy₂, h₁₂, hle, rfl⟩, ?_, ?_⟩⟩
  · rw [heq]
    exact dvd_mul_right _ _
  · rwa [heq, Nat.mul_div_cancel_left p₃ (Nat.mul_pos h₁.pos h₂.pos)]

/-- **The sifted sum bounds the count `T`.** The count `tripleCount N z y` is at most the
sifted sum of the sieve for `pairProducts N z y y`, plus `u`. -/
theorem tripleCount_le_siftedSum_add (z y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (tripleCount N z y : ℝ) ≤ (switchedSieve N (pairProducts N z y y) u X).siftedSum + u := by
  rw [tripleCount]
  refine card_le_siftedSum_switchedSieve_add N _ X hu fun p hp => ?_
  simp only [mem_filter, mem_range] at hp
  exact ⟨by omega, hp.2.1, one_le_switchWeight_of_isTriple (by omega) hp.2.2⟩

/-- **The sifted sum bounds the count `T₃`.** The count `tripleCount3 N y` is at most the
sifted sum of the sieve for `pairProducts N y (N + 3) y`, plus `u`. -/
theorem tripleCount3_le_siftedSum_add (y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (tripleCount3 N y : ℝ) ≤
      (switchedSieve N (pairProducts N y (N + 3) y) u X).siftedSum + u := by
  rw [tripleCount3]
  refine card_le_siftedSum_switchedSieve_add N _ X hu fun p hp => ?_
  simp only [mem_filter, mem_range] at hp
  exact ⟨by omega, hp.2.1, one_le_switchWeight_of_isTriple3 (by omega) hp.2.2⟩

/-! ### The main term -/

/-- The partial products of the twin prime constant decrease. -/
theorem twinProduct_anti {z u : ℝ} (h : z ≤ u) : twinProduct u ≤ twinProduct z := by
  have hsub : primesBetween 3 z ⊆ primesBetween 3 u := fun p hp => by
    rw [mem_primesBetween] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans_le h⟩
  rw [twinProduct, twinProduct, ← prod_sdiff hsub]
  refine mul_le_of_le_one_left (twinProduct_pos z).le (prod_le_one₀ (fun p hp => ?_) fun p hp => ?_)
  · exact (twinProduct_factor_pos (three_le_of_mem_primesBetween (mem_sdiff.mp hp).1)).le
  · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith

/-- **The main term does not depend on the sieving level.** For `2 < z ≤ u`,
`mainProduct u * log u ≤ mainProduct z * log z + C / log z`. Both products are
`2 * exp (-γ)` times a partial product of the twin prime constant, up to `C / log`. -/
theorem mainProduct_mul_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z u : ℝ, 2 < z → z ≤ u →
      mainProduct u * log u ≤ mainProduct z * log z + C / log z := by
  obtain ⟨C, hC0, hC⟩ := abs_mainProduct_sub_le
  refine ⟨2 * C, by positivity, fun z u hz hzu => ?_⟩
  have hlz : 0 < log z := log_pos (by linarith)
  have hlu : 0 < log u := log_pos (by linarith)
  have hlzu : log z ≤ log u := log_le_log (by linarith) hzu
  have hu := (abs_le.mp (hC u (by linarith))).2
  have hz' := (abs_le.mp (hC z hz)).1
  have hE : 0 < exp (-eulerMascheroniConstant) := exp_pos _
  have h1 : mainProduct u * log u ≤
      2 * exp (-eulerMascheroniConstant) * twinProduct u + C / log u := by
    have := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp hu) hlu.le
    have heq : (2 * exp (-eulerMascheroniConstant) * twinProduct u / log u + C / log u ^ 2) *
        log u = 2 * exp (-eulerMascheroniConstant) * twinProduct u + C / log u := by
      field_simp
    linarith
  have h2 : 2 * exp (-eulerMascheroniConstant) * twinProduct z - C / log z ≤
      mainProduct z * log z := by
    have hle : 2 * exp (-eulerMascheroniConstant) * twinProduct z / log z - C / log z ^ 2 ≤
        mainProduct z := by linarith
    have := mul_le_mul_of_nonneg_right hle hlz.le
    have heq : (2 * exp (-eulerMascheroniConstant) * twinProduct z / log z - C / log z ^ 2) *
        log z = 2 * exp (-eulerMascheroniConstant) * twinProduct z - C / log z := by
      field_simp
    linarith
  have h3 : 2 * exp (-eulerMascheroniConstant) * twinProduct u ≤
      2 * exp (-eulerMascheroniConstant) * twinProduct z :=
    mul_le_mul_of_nonneg_left (twinProduct_anti hzu) (by positivity)
  have h4 : C / log u ≤ C / log z := div_le_div_of_nonneg_left hC0 hlz hlzu
  have h5 : 2 * C / log z = C / log z + C / log z := by ring
  linarith

/-- **The linear sieve for the sieve of the switching step.** If `Challenge.LinearSieve` holds,
then for `2 < z ≤ u ≤ D ≤ u ^ 3` the sifted sum is at most
`X * (2 * exp γ / log D * (mainProduct z * log z + C / log z) + C * (log D) ^ (-1 / 6))` plus
the remainder sum to level `D`. The constant `C` depends on `F` and `f` only. -/
theorem siftedSum_switchedSieve_le (h : Challenge.LinearSieve) {F f : ℝ → ℝ}
    (hFf : Challenge.IsLinearSievePair F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (M : Finset ℕ) (z u D X : ℝ), 0 ≤ X → 2 < z → z ≤ u → u ≤ D →
      D ≤ u ^ 3 →
      (switchedSieve N M u X).siftedSum ≤
        X * (2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) +
            C * log D ^ (-(1 / 6) : ℝ)) +
          ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
            |(switchedSieve N M u X).rem d| := by
  obtain ⟨L, -, hL⟩ := switchedSieve_dimension_one
  obtain ⟨C₁, hC₁⟩ := h F f hFf L
  obtain ⟨C₂, hC₂0, hC₂⟩ := mainProduct_mul_log_le
  refine ⟨max |C₁| C₂, le_max_of_le_right hC₂0, fun N M z u D X hX hz hzu huD hD3 => ?_⟩
  set C := max |C₁| C₂ with hCdef
  have hu2 : 2 < u := hz.trans_le hzu
  have hlz : 0 < log z := log_pos (by linarith)
  have hlu : 0 < log u := log_pos (by linarith)
  have hlD : 0 < log D := log_pos (by linarith)
  have hluD : log u ≤ log D := log_le_log (by linarith) huD
  have hlD3 : log D ≤ 3 * log u := by
    have := log_le_log (by linarith : (0 : ℝ) < D) hD3
    rwa [log_pow, Nat.cast_ofNat] at this
  have hbound := (hC₁ (switchedSieve N M u X) u D hX hu2.le
    (fun p hp => lt_of_mem_primeFactors_switchedSieve N M u X hp) (hL N M u X)).1 huD
  rw [prod_primeFactors_switchedSieve, switchedSieve_totalMass, switchedSieve_prodPrimes]
    at hbound
  refine hbound.trans (add_le_add ?_ le_rfl)
  -- The value of `F` at `s = log D / log u ≤ 3`.
  have hs0 : 0 < log D / log u := div_pos hlD hlu
  have hs3 : log D / log u ≤ 3 := (div_le_iff₀ hlu).mpr hlD3
  have hF : F (log D / log u) = 2 * exp eulerMascheroniConstant * log u / log D := by
    rw [hFf.2.2.1 _ hs0 hs3]
    field_simp
  have hpow : 0 ≤ log D ^ (-(1 / 6) : ℝ) := rpow_nonneg hlD.le _
  have hmp := mainProduct_pos u
  have hmp1 := mainProduct_le_one u
  have hE : 0 < exp eulerMascheroniConstant := exp_pos _
  have hmain : mainProduct u * F (log D / log u) ≤
      2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) := by
    have h1 := (hC₂ z u hz hzu).trans (add_le_add (le_refl (mainProduct z * log z))
      (div_le_div_of_nonneg_right (le_max_right |C₁| C₂) hlz.le))
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2 * exp eulerMascheroniConstant / log D by positivity)
    have heq : mainProduct u * F (log D / log u) =
        2 * exp eulerMascheroniConstant / log D * (mainProduct u * log u) := by
      rw [hF]
      ring
    rw [heq]
    exact h2
  have herr : mainProduct u * (C₁ * log D ^ (-(1 / 6) : ℝ)) ≤ C * log D ^ (-(1 / 6) : ℝ) := by
    have h1 : C₁ * log D ^ (-(1 / 6) : ℝ) ≤ C * log D ^ (-(1 / 6) : ℝ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans (le_max_left _ _)) hpow
    have h2 : 0 ≤ C * log D ^ (-(1 / 6) : ℝ) :=
      mul_nonneg (le_max_of_le_right hC₂0) hpow
    calc mainProduct u * (C₁ * log D ^ (-(1 / 6) : ℝ))
        ≤ mainProduct u * (C * log D ^ (-(1 / 6) : ℝ)) := mul_le_mul_of_nonneg_left h1 hmp.le
      _ ≤ 1 * (C * log D ^ (-(1 / 6) : ℝ)) := mul_le_mul_of_nonneg_right hmp1 h2
      _ = C * log D ^ (-(1 / 6) : ℝ) := one_mul _
  calc X * mainProduct u * (F (log D / log u) + C₁ * log D ^ (-(1 / 6) : ℝ))
      = X * (mainProduct u * F (log D / log u) +
          mainProduct u * (C₁ * log D ^ (-(1 / 6) : ℝ))) := by ring
    _ ≤ X * (2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) +
          C * log D ^ (-(1 / 6) : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain herr) hX

/-- **The switching step, with the remainder sum as a hypothesis.** Let `Challenge.LinearSieve`
hold. Let `S` be a set of primes `p ≤ N` such that `p + 2 = m * k` for some `m ∈ M` and some
prime `k`. Let `E` bound the sum over the divisors `d ≤ D` of the sieving product of
`|productCount N M d - X / φ d|`. Then for `2 < z ≤ u ≤ D ≤ u ^ 3` the number of members of
`S` is at most
`X * (2 * exp γ / log D * (mainProduct z * log z + C / log z) + C * (log D) ^ (-1 / 6))
  + E + u`. -/
theorem card_le_of_linearSieve (h : Challenge.LinearSieve) {F f : ℝ → ℝ}
    (hFf : Challenge.IsLinearSievePair F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (M S : Finset ℕ) (z u D X E : ℝ), 0 ∉ M →
      (∀ p ∈ S, p ≤ N ∧ p.Prime ∧ 1 ≤ switchWeight M p) →
      0 ≤ X → 2 < z → z ≤ u → u ≤ D → D ≤ u ^ 3 →
      ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(productCount N M d : ℝ) - X / φ d| ≤ E →
      (#S : ℝ) ≤
        X * (2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) +
            C * log D ^ (-(1 / 6) : ℝ)) + E + u := by
  obtain ⟨C, hC0, hC⟩ := siftedSum_switchedSieve_le h hFf
  refine ⟨C, hC0, fun N M S z u D X E h0 hS hX hz hzu huD hD3 hE => ?_⟩
  have h1 := card_le_siftedSum_switchedSieve_add N M X (by linarith : (0 : ℝ) ≤ u) hS
  have h2 := hC N M z u D X hX hz hzu huD hD3
  have hrem : ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
      |(switchedSieve N M u X).rem d| =
      ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(productCount N M d : ℝ) - X / φ d| :=
    sum_congr rfl fun d hd => by
      rw [rem_switchedSieve N u X h0
        ((odd_oddPrimorial u).of_dvd_nat (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))]
  rw [hrem] at h2
  linarith

/-- **The switching step for the count `T`**, with the remainder sum as a hypothesis. The set
is `pairProducts N z y y`. See `card_le_of_linearSieve`. -/
theorem tripleCount_le_of_linearSieve (h : Challenge.LinearSieve) {F f : ℝ → ℝ}
    (hFf : Challenge.IsLinearSievePair F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z y u D X E : ℝ),
      0 ≤ X → 2 < z → z ≤ u → u ≤ D → D ≤ u ^ 3 →
      ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(productCount N (pairProducts N z y y) d : ℝ) - X / φ d| ≤ E →
      (tripleCount N z y : ℝ) ≤
        X * (2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) +
            C * log D ^ (-(1 / 6) : ℝ)) + E + u := by
  obtain ⟨C, hC0, hC⟩ := card_le_of_linearSieve h hFf
  refine ⟨C, hC0, fun N z y u D X E hX hz hzu huD hD3 hE => ?_⟩
  rw [tripleCount]
  refine hC N _ _ z u D X E (zero_notMem_pairProducts N z y y) (fun p hp => ?_) hX hz hzu huD
    hD3 hE
  simp only [mem_filter, mem_range] at hp
  exact ⟨by omega, hp.2.1, one_le_switchWeight_of_isTriple (by omega) hp.2.2⟩

/-- **The switching step for the count `T₃`**, with the remainder sum as a hypothesis. The
set is `pairProducts N y (N + 3) y`. See `card_le_of_linearSieve`. -/
theorem tripleCount3_le_of_linearSieve (h : Challenge.LinearSieve) {F f : ℝ → ℝ}
    (hFf : Challenge.IsLinearSievePair F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z y u D X E : ℝ),
      0 ≤ X → 2 < z → z ≤ u → u ≤ D → D ≤ u ^ 3 →
      ∑ d ∈ (oddPrimorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(productCount N (pairProducts N y (N + 3) y) d : ℝ) - X / φ d| ≤ E →
      (tripleCount3 N y : ℝ) ≤
        X * (2 * exp eulerMascheroniConstant / log D * (mainProduct z * log z + C / log z) +
            C * log D ^ (-(1 / 6) : ℝ)) + E + u := by
  obtain ⟨C, hC0, hC⟩ := card_le_of_linearSieve h hFf
  refine ⟨C, hC0, fun N z y u D X E hX hz hzu huD hD3 hE => ?_⟩
  rw [tripleCount3]
  refine hC N _ _ z u D X E (zero_notMem_pairProducts N y (N + 3) y) (fun p hp => ?_) hX hz hzu
    huD hD3 hE
  simp only [mem_filter, mem_range] at hp
  exact ⟨by omega, hp.2.1, one_le_switchWeight_of_isTriple3 (by omega) hp.2.2⟩

end LeanSieve.Chen
