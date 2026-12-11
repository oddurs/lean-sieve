/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.Chen.Weighted

/-!
# Chen's weighted sieve inequality with a class of three large primes

`LeanSieve.Chen.chen_weighted_inequality` needs `N + 2 < y ^ 3`. So `y` is above
`N ^ (1 / 3)`. This file replaces that hypothesis by `N + 2 < y ^ 4` and `N + 2 < z * y ^ 3`.
The pair `z = N ^ (1 / 8)`, `y = N ^ (3 / 10)` satisfies the new hypotheses for large `N`,
because `4 * (3 / 10)` and `1 / 8 + 3 * (3 / 10)` are greater than 1.

A number `a = p + 2` below `y ^ 4` can now be a product of three primes that are all at least
`y`. The count `tripleCount3 N y` takes these `a` away with weight 1.

## Main results

* `IsTriple3`, `tripleCount3`: `p + 2 = p₁ * p₂ * p₃` for primes with `y ≤ p₁ ≤ p₂ ≤ p₃`.
* `weight3_le`: the bound for the weight of one number `a`.
* `chen_weighted_inequality_three`:
  `siftedCount - (1 / 2) * ∑ q, siftedCountDvd q - (1 / 2) * tripleCount - tripleCount3
    - squareCount ≤ p2Count`.
* `tripleCount3_eq_zero`: `tripleCount3 N y = 0` when `N + 2 < y ^ 3`. So the new inequality
  gives `chen_weighted_inequality` again under the old hypothesis.

## Method

The weight of `a` is `1 - (1 / 2) * ω - (1 / 2) * t - t₃`. Here `ω` is the number of primes `q`
with `z ≤ q < y` and `q ∣ a`. The number `t` is 1 when `a` is a product `p₁ * p₂ * p₃` with
`z ≤ p₁ < y ≤ p₂ ≤ p₃`, and `t₃` is 1 when all three primes are at least `y`. Let no square
`q ^ 2` divide `a`.

* `ω ≥ 2`: the weight is at most 0.
* `ω = 1`: `a = q * b`, and `b ≤ a / z < y ^ 3`. So `b` is 1, a prime, or a product of two
  primes. In the last case `t = 1`, and the weight is at most 0.
* `ω = 0`: `a < y ^ 4`, so `a` is a prime, a product of two primes, or a product of three
  primes. In the last case `t₃ = 1`, and the weight is at most 0.

The hypothesis `N + 2 < z * y ^ 3` is necessary for the case `ω = 1` only. The hypothesis
`N + 2 < y ^ 4` is necessary for the case `ω = 0` only. The proof has the structure of the
proof of `chen_weighted_inequality`. It does not follow a source.
-/

@[expose] public noncomputable section

namespace LeanSieve.Chen

open Finset Challenge

/-- `a = p₁ * p₂ * p₃` for primes with `y ≤ p₁ ≤ p₂ ≤ p₃`. -/
def IsTriple3 (y : ℝ) (a : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    y ≤ p₁ ∧ p₁ ≤ p₂ ∧ p₂ ≤ p₃ ∧ a = p₁ * p₂ * p₃

open Classical in
/-- The count `T₃`: the primes `p ≤ N` such that `p + 2 = p₁ * p₂ * p₃` for primes with
`y ≤ p₁ ≤ p₂ ≤ p₃`. -/
def tripleCount3 (N : ℕ) (y : ℝ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ IsTriple3 y (p + 2)}

/-- A product of three primes, each at least `y`, is at least `y ^ 3`. -/
theorem IsTriple3.le {y : ℝ} (hy : 0 ≤ y) {a : ℕ} (h : IsTriple3 y a) : y ^ 3 ≤ a := by
  obtain ⟨p₁, p₂, p₃, -, -, -, hy₁, h₁₂, h₂₃, rfl⟩ := h
  have h₂ : y ≤ p₂ := hy₁.trans (by exact_mod_cast h₁₂)
  have h₃ : y ≤ p₃ := h₂.trans (by exact_mod_cast h₂₃)
  calc y ^ 3 = y * y * y := by ring
    _ ≤ (p₁ : ℝ) * p₂ * p₃ := by gcongr
    _ = ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by push_cast; ring

/-- The count `T₃` is zero under the hypothesis of `chen_weighted_inequality`. -/
theorem tripleCount3_eq_zero (N : ℕ) {y : ℝ} (hy : 0 ≤ y) (hN : (N + 2 : ℝ) < y ^ 3) :
    tripleCount3 N y = 0 := by
  classical
  rw [tripleCount3, card_eq_zero, filter_eq_empty_iff]
  rintro p hp ⟨-, h⟩
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hp)
  have := h.le hy
  push_cast at this
  linarith

/-- A positive number below `y ^ 4` with each prime factor at least `y` is 1, a prime, a
product of two primes, or a product of three primes. -/
theorem eq_one_or_prime_or_mul_or_isTriple3_of_isRough {y : ℝ} (hy : 1 < y) {b : ℕ}
    (hb : b ≠ 0) (hrough : IsRough y b) (hlt : (b : ℝ) < y ^ 4) :
    b = 1 ∨ b.Prime ∨ (∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧ b = p₂ * p₃) ∨
      IsTriple3 y b := by
  by_cases h1 : b = 1
  · exact .inl h1
  right
  obtain ⟨c, hc⟩ := Nat.minFac_dvd b
  have hp := Nat.minFac_prime h1
  have hpy := hrough _ hp (Nat.minFac_dvd b)
  have hcb : c ∣ b := Dvd.intro_left _ hc.symm
  have hc0 : c ≠ 0 := fun h => hb (Nat.eq_zero_of_zero_dvd (h ▸ hcb))
  have hroughc : IsRough y c := fun r hr hrc => hrough r hr (hrc.trans hcb)
  -- The cofactor of the least prime factor is below `y ^ 3`.
  have hclt : (c : ℝ) < y ^ 3 := by
    have hbR : (b : ℝ) = (b.minFac : ℝ) * c := by exact_mod_cast hc
    by_contra hcon
    have : y ^ 4 ≤ (b : ℝ) :=
      calc y ^ 4 = y * y ^ 3 := by ring
        _ ≤ (b.minFac : ℝ) * c := by gcongr; exact not_lt.mp hcon
        _ = b := hbR.symm
    linarith
  rcases eq_one_or_prime_or_mul_of_isRough hy hc0 hroughc hclt with
    h | h | ⟨p₂, p₃, h₂, h₃, -, h₂₃, h⟩
  · left
    rw [h, mul_one] at hc
    rw [hc]
    exact hp
  · exact .inr (.inl ⟨b.minFac, c, hp, h, hpy, Nat.minFac_le_of_dvd h.two_le hcb, hc⟩)
  · exact .inr (.inr ⟨b.minFac, p₂, p₃, hp, h₂, h₃, hpy,
      Nat.minFac_le_of_dvd h₂.two_le ((Dvd.intro _ h.symm).trans hcb), h₂₃,
      hc.trans (by rw [h, mul_assoc])⟩)

open Classical in
/-- The weight of `a` is at most 1 when `a` is a prime or a product of two primes, at most 1
when a square `q ^ 2` divides `a`, and at most 0 otherwise. -/
theorem weight3_le {z y : ℝ} (hz : 1 < z) (hzy : z ≤ y) {a : ℕ} (ha : 1 < a)
    (hlt : (a : ℝ) < y ^ 4) (hlt' : (a : ℝ) < z * y ^ 3) (hrough : IsRough z a) :
    (1 : ℝ) - 1 / 2 * #{q ∈ primesBetween z y | q ∣ a} - 1 / 2 * (if IsTriple z y a then 1 else 0)
        - (if IsTriple3 y a then 1 else 0)
      ≤ (if IsP2 a then 1 else 0) + (if HasSquare z y a then 1 else 0) := by
  set s := {q ∈ primesBetween z y | q ∣ a} with hs
  have hs0 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
  by_cases hsq : HasSquare z y a
  · simp only [hsq, ↓reduceIte]
    split_ifs <;> linarith
  simp only [hsq, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ #s
  · have : (2 : ℝ) ≤ #s := by exact_mod_cast h2
    split_ifs <;> linarith
  have hy : 1 < y := hz.trans_le hzy
  have hmem : ∀ r : ℕ, r.Prime → r ∣ a → (r : ℝ) < y → r ∈ s := fun r hr hra hry =>
    mem_filter.mpr ⟨mem_primesBetween.mpr ⟨hr, hrough r hr hra, hry⟩, hra⟩
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · -- No prime factor is below `y`, so `a` has at most three prime factors.
    have hroughy : IsRough y a := by
      intro r hr hra
      by_contra hry
      have := hmem r hr hra (lt_of_not_ge hry)
      simp [he] at this
    rcases eq_one_or_prime_or_mul_or_isTriple3_of_isRough hy (by omega) hroughy hlt with
      h | h | ⟨p₂, p₃, h₂, h₃, -, -, h⟩ | h
    · omega
    · have hP2 : IsP2 a := .inl h
      simp only [hP2, ↓reduceIte]
      split_ifs <;> linarith
    · have hP2 : IsP2 a := .inr ⟨p₂, p₃, h₂, h₃, h⟩
      simp only [hP2, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [h, ↓reduceIte]
      split_ifs <;> linarith
  · -- Exactly one prime factor `q` is below `y`, and `a = q * b` with `b` coprime to `q`.
    have hcard : #s = 1 := by
      have := card_pos.mpr ⟨q, hq⟩
      omega
    obtain ⟨hqmem, b, hb⟩ := mem_filter.mp hq
    obtain ⟨hqp, hzq, hqy⟩ := mem_primesBetween.mp hqmem
    have hqb : ¬q ∣ b := fun ⟨c, hc⟩ => hsq ⟨q, hqmem, ⟨c, by rw [hb, hc]; ring⟩⟩
    have hba : b ∣ a := Dvd.intro_left _ hb.symm
    have hb0 : b ≠ 0 := fun h => by
      rw [h, mul_zero] at hb
      omega
    have hroughb : IsRough y b := by
      intro r hr hrb
      by_contra hry
      have hrs := hmem r hr (hrb.trans hba) (lt_of_not_ge hry)
      have hrq : r = q := card_le_one.mp hcard.le r hrs q hq
      exact hqb (hrq ▸ hrb)
    -- The cofactor `b` is at most `a / z`, so `b` is below `y ^ 3`.
    have hblt : (b : ℝ) < y ^ 3 := by
      have haR : (a : ℝ) = (q : ℝ) * b := by exact_mod_cast hb
      by_contra hcon
      have : z * y ^ 3 ≤ (a : ℝ) :=
        calc z * y ^ 3 ≤ (q : ℝ) * b := by gcongr; exact not_lt.mp hcon
          _ = a := haR.symm
      linarith
    rw [hcard]
    rcases eq_one_or_prime_or_mul_of_isRough hy hb0 hroughb hblt with
      h | h | ⟨p₂, p₃, h₂, h₃, hy₂, h₂₃, h⟩
    · have hP2 : IsP2 a := .inl (by rwa [hb, h, mul_one])
      simp only [hP2, ↓reduceIte]
      split_ifs <;> norm_num
    · have hP2 : IsP2 a := .inr ⟨q, b, hqp, h, hb⟩
      simp only [hP2, ↓reduceIte]
      split_ifs <;> norm_num
    · have hT : IsTriple z y a :=
        ⟨q, p₂, p₃, hqp, h₂, h₃, hzq, hqy, hy₂, h₂₃, by rw [hb, h, mul_assoc]⟩
      simp only [hT, ↓reduceIte]
      split_ifs <;> norm_num

/-- **Chen's weighted sieve inequality with a class of three large primes.** Let `1 < z ≤ y`,
`N + 2 < y ^ 4` and `N + 2 < z * y ^ 3`. Then
`S - (1 / 2) * ∑ q, S_q - (1 / 2) * T - T₃ - E ≤ R`. The sum is over the primes `q` with
`z ≤ q < y`. The counts `S`, `S_q`, `T`, `T₃`, `E` and `R` are `siftedCount`,
`siftedCountDvd`, `tripleCount`, `tripleCount3`, `squareCount` and `p2Count`. -/
theorem chen_weighted_inequality_three (N : ℕ) {z y : ℝ} (hz : 1 < z) (hzy : z ≤ y)
    (hN : (N + 2 : ℝ) < y ^ 4) (hN' : (N + 2 : ℝ) < z * y ^ 3) :
    (siftedCount N z : ℝ) - 1 / 2 * ∑ q ∈ primesBetween z y, (siftedCountDvd N z q : ℝ)
      - 1 / 2 * tripleCount N z y - tripleCount3 N y - squareCount N z y ≤ p2Count N := by
  classical
  set P := {p ∈ range (N + 1) | p.Prime ∧ IsRough z (p + 2)} with hP
  have hpoint : ∀ p ∈ P,
      (1 : ℝ) - 1 / 2 * ∑ q ∈ primesBetween z y, (if q ∣ p + 2 then 1 else 0)
        - 1 / 2 * (if IsTriple z y (p + 2) then 1 else 0)
        - (if IsTriple3 y (p + 2) then 1 else 0)
      ≤ (if IsP2 (p + 2) then 1 else 0) + (if HasSquare z y (p + 2) then 1 else 0) := by
    intro p hp
    obtain ⟨hpN, -, hrough⟩ := mem_filter.mp hp
    have hpN' : (p : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hpN)
    have hlt : ((p + 2 : ℕ) : ℝ) < y ^ 4 := by
      push_cast
      linarith
    have hlt' : ((p + 2 : ℕ) : ℝ) < z * y ^ 3 := by
      push_cast
      linarith
    have := weight3_le hz hzy (by omega) hlt hlt' hrough
    rwa [← sum_boole] at this
  have hsum := sum_le_sum hpoint
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    at hsum
  rw [sum_comm] at hsum
  simp only [sum_boole] at hsum
  have hS : #P = siftedCount N z := rfl
  have hSq : ∀ q, #{p ∈ P | q ∣ p + 2} = siftedCountDvd N z q := fun q => by
    rw [siftedCountDvd]
    congr 1
    ext p
    simp only [hP, mem_filter]
    tauto
  have hT : (#{p ∈ P | IsTriple z y (p + 2)} : ℝ) ≤ tripleCount N z y := by
    exact_mod_cast card_le_card fun p => by
      simp only [hP, mem_filter]
      tauto
  have hT3 : (#{p ∈ P | IsTriple3 y (p + 2)} : ℝ) ≤ tripleCount3 N y := by
    exact_mod_cast card_le_card fun p => by
      simp only [hP, mem_filter]
      tauto
  have hR : (#{p ∈ P | IsP2 (p + 2)} : ℝ) ≤ p2Count N := by
    exact_mod_cast card_le_card fun p => by
      simp only [hP, mem_filter]
      tauto
  have hE : (#{p ∈ P | HasSquare z y (p + 2)} : ℝ) ≤ squareCount N z y := by
    exact_mod_cast card_le_card fun p => by
      simp only [hP, mem_filter]
      tauto
  simp only [hSq, hS] at hsum
  linarith

end LeanSieve.Chen
