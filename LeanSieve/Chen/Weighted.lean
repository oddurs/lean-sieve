/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.Chen
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Chen's weighted sieve inequality

Fix a natural number `N` and reals `1 < z ≤ y` with `N + 2 < y ^ 3`. For a prime `p ≤ N` put
`a = p + 2`. This file defines five counts of the primes `p ≤ N`:

* `siftedCount N z`: each prime factor of `a` is at least `z`.
* `siftedCountDvd N z q`: `q ∣ a`, and each prime factor of `a` is at least `z`.
* `tripleCount N z y`: `a = p₁ * p₂ * p₃` for primes with `z ≤ p₁ < y ≤ p₂ ≤ p₃`.
* `squareCount N z y`: a prime `q` with `z ≤ q < y` has `q ^ 2 ∣ a`.
* `p2Count N`: `a` is a prime or a product of two primes.

The main result is `chen_weighted_inequality`:
`siftedCount - (1 / 2) * ∑ q, siftedCountDvd q - (1 / 2) * tripleCount - squareCount ≤ p2Count`.
The sum is over the primes `q` with `z ≤ q < y`.

The proof gives each `a` the weight `1 - (1 / 2) * ω - (1 / 2) * t`. Here `ω` is the number of
primes `q` with `z ≤ q < y` and `q ∣ a`, and `t` is 1 when `a` is a product of three primes as
above and 0 otherwise. The weight is at most 1. When no square `q ^ 2` divides `a`, a positive
weight implies that `a` is a prime or a product of two primes. See `weight_le`.

The weights are the weights of Chen's argument, as `docs/blueprint.md` describes them. The
blueprint cites J. R. Chen, Sci. Sinica 16 (1973), 157–176, and M. B. Nathanson, *Additive
Number Theory: The Classical Bases*, Chapter 10. The proof in this file is self-contained. It
was not compared with these sources line by line.
-/

@[expose] public noncomputable section

namespace LeanSieve.Chen

open Finset Challenge

/-- Each prime factor of `a` is at least `z`. -/
def IsRough (z : ℝ) (a : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ a → z ≤ q

open Classical in
/-- The primes `q` with `z ≤ q < y`. -/
def primesBetween (z y : ℝ) : Finset ℕ := {q ∈ range ⌈y⌉₊ | q.Prime ∧ z ≤ q}

theorem mem_primesBetween {z y : ℝ} {q : ℕ} :
    q ∈ primesBetween z y ↔ q.Prime ∧ z ≤ q ∧ (q : ℝ) < y := by
  simp only [primesBetween, mem_filter, mem_range, Nat.lt_ceil]
  tauto

/-- `a = p₁ * p₂ * p₃` for primes with `z ≤ p₁ < y ≤ p₂ ≤ p₃`. -/
def IsTriple (z y : ℝ) (a : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧ a = p₁ * p₂ * p₃

/-- A prime `q` with `z ≤ q < y` has `q ^ 2 ∣ a`. -/
def HasSquare (z y : ℝ) (a : ℕ) : Prop := ∃ q ∈ primesBetween z y, q ^ 2 ∣ a

open Classical in
/-- The count `S`: the primes `p ≤ N` such that each prime factor of `p + 2` is at least
`z`. -/
def siftedCount (N : ℕ) (z : ℝ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ IsRough z (p + 2)}

open Classical in
/-- The count `S_q`: the primes `p ≤ N` such that `q ∣ p + 2` and each prime factor of `p + 2`
is at least `z`. -/
def siftedCountDvd (N : ℕ) (z : ℝ) (q : ℕ) : ℕ :=
  #{p ∈ range (N + 1) | p.Prime ∧ q ∣ p + 2 ∧ IsRough z (p + 2)}

open Classical in
/-- The count `T`: the primes `p ≤ N` such that `p + 2 = p₁ * p₂ * p₃` for primes with
`z ≤ p₁ < y ≤ p₂ ≤ p₃`. -/
def tripleCount (N : ℕ) (z y : ℝ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ IsTriple z y (p + 2)}

open Classical in
/-- The count `E`: the primes `p ≤ N` such that a prime `q` with `z ≤ q < y` has
`q ^ 2 ∣ p + 2`. -/
def squareCount (N : ℕ) (z y : ℝ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ HasSquare z y (p + 2)}

open Classical in
/-- The count `R`: the primes `p ≤ N` such that `p + 2` is a prime or a product of two
primes. -/
def p2Count (N : ℕ) : ℕ := #{p ∈ range (N + 1) | p.Prime ∧ IsP2 (p + 2)}

/-- `p2Count N` is the count in `Challenge.ChenTwinCountBound`. -/
theorem ncard_eq_p2Count (N : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ IsP2 (p + 2)}.ncard = p2Count N := by
  rw [p2Count, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- A product of three primes, each at least `z`, has no prime factor below `z`. -/
theorem IsTriple.isRough {z y : ℝ} (hzy : z ≤ y) {a : ℕ} (h : IsTriple z y a) : IsRough z a := by
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, hz₁, -, hy₂, h₂₃, rfl⟩ := h
  have h₂₃' : (p₂ : ℝ) ≤ p₃ := by exact_mod_cast h₂₃
  intro r hr hdvd
  rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq hr h₁).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hr h₂).mp h]
      linarith
  · rw [(Nat.prime_dvd_prime_iff_eq hr h₃).mp h]
    linarith

/-- A positive number below `y ^ 3` with each prime factor at least `y` is 1, a prime, or a
product of two primes. -/
theorem eq_one_or_prime_or_mul_of_isRough {y : ℝ} (hy : 1 < y) {b : ℕ} (hb : b ≠ 0)
    (hrough : IsRough y b) (hlt : (b : ℝ) < y ^ 3) :
    b = 1 ∨ b.Prime ∨ ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧ b = p₂ * p₃ := by
  by_cases h1 : b = 1
  · exact .inl h1
  right
  obtain ⟨c, hc⟩ := Nat.minFac_dvd b
  have hp := Nat.minFac_prime h1
  have hpy := hrough _ hp (Nat.minFac_dvd b)
  by_cases hc1 : c = 1
  · left
    rw [hc1, mul_one] at hc
    rw [hc]
    exact hp
  right
  obtain ⟨d, hd⟩ := Nat.minFac_dvd c
  have hp' := Nat.minFac_prime hc1
  have hcb : c ∣ b := Dvd.intro_left _ hc.symm
  have hp'b : c.minFac ∣ b := (Nat.minFac_dvd c).trans hcb
  by_cases hd1 : d = 1
  · rw [hd1, mul_one] at hd
    exact ⟨b.minFac, c.minFac, hp, hp', hpy, Nat.minFac_le_of_dvd hp'.two_le hp'b,
      hc.trans (by rw [← hd])⟩
  -- A third prime factor makes `b` at least `y ^ 3`.
  exfalso
  have hdb : d ∣ b := (Dvd.intro_left _ hd.symm).trans hcb
  have hry := hrough _ (Nat.minFac_prime hd1) ((Nat.minFac_dvd d).trans hdb)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hb (Nat.eq_zero_of_zero_dvd (h ▸ hdb))
  have hdr : (d.minFac : ℝ) ≤ d := by exact_mod_cast Nat.minFac_le hd0
  have hp'y := hrough _ hp' hp'b
  have hbR : (b : ℝ) = (b.minFac : ℝ) * c := by exact_mod_cast hc
  have hcR : (c : ℝ) = (c.minFac : ℝ) * d := by exact_mod_cast hd
  have : y ^ 3 ≤ b :=
    calc y ^ 3 = y * (y * y) := by ring
      _ ≤ b.minFac * (c.minFac * d) := by gcongr; linarith
      _ = b := by rw [hbR, hcR]
  linarith

open Classical in
/-- The weight of `a` is at most 1 when `a` is a prime or a product of two primes, at most 1
when a square `q ^ 2` divides `a`, and at most 0 otherwise. -/
theorem weight_le {z y : ℝ} (hz : 1 < z) (hzy : z ≤ y) {a : ℕ} (ha : 1 < a)
    (hlt : (a : ℝ) < y ^ 3) (hrough : IsRough z a) :
    (1 : ℝ) - 1 / 2 * #{q ∈ primesBetween z y | q ∣ a} - 1 / 2 * (if IsTriple z y a then 1 else 0)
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
  · -- No prime factor is below `y`, so `a` has at most two prime factors.
    have hroughy : IsRough y a := by
      intro r hr hra
      by_contra hry
      have := hmem r hr hra (lt_of_not_ge hry)
      simp [he] at this
    have hP2 : IsP2 a := by
      rcases eq_one_or_prime_or_mul_of_isRough hy (by omega) hroughy hlt with
        h | h | ⟨p₂, p₃, h₂, h₃, -, -, h⟩
      · omega
      · exact .inl h
      · exact .inr ⟨p₂, p₃, h₂, h₃, h⟩
    simp only [hP2, ↓reduceIte]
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
    have hblt : (b : ℝ) < y ^ 3 :=
      lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (by omega) hba) hlt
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

/-- **Chen's weighted sieve inequality.** Let `1 < z ≤ y` and `N + 2 < y ^ 3`. Then
`S - (1 / 2) * ∑ q, S_q - (1 / 2) * T - E ≤ R`. The sum is over the primes `q` with
`z ≤ q < y`. The counts `S`, `S_q`, `T`, `E` and `R` are `siftedCount`, `siftedCountDvd`,
`tripleCount`, `squareCount` and `p2Count`. -/
theorem chen_weighted_inequality (N : ℕ) {z y : ℝ} (hz : 1 < z) (hzy : z ≤ y)
    (hN : (N + 2 : ℝ) < y ^ 3) :
    (siftedCount N z : ℝ) - 1 / 2 * ∑ q ∈ primesBetween z y, (siftedCountDvd N z q : ℝ)
      - 1 / 2 * tripleCount N z y - squareCount N z y ≤ p2Count N := by
  classical
  set P := {p ∈ range (N + 1) | p.Prime ∧ IsRough z (p + 2)} with hP
  have hpoint : ∀ p ∈ P,
      (1 : ℝ) - 1 / 2 * ∑ q ∈ primesBetween z y, (if q ∣ p + 2 then 1 else 0)
        - 1 / 2 * (if IsTriple z y (p + 2) then 1 else 0)
      ≤ (if IsP2 (p + 2) then 1 else 0) + (if HasSquare z y (p + 2) then 1 else 0) := by
    intro p hp
    obtain ⟨hpN, -, hrough⟩ := mem_filter.mp hp
    have hlt : ((p + 2 : ℕ) : ℝ) < y ^ 3 := by
      have : (p : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hpN)
      push_cast
      linarith
    have := weight_le hz hzy (by omega) hlt hrough
    rwa [← sum_boole] at this
  have hsum := sum_le_sum hpoint
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    at hsum
  rw [sum_comm] at hsum
  simp only [sum_boole] at hsum
  have hS : #P = siftedCount N z := rfl
  have hSq : ∀ q, #{p ∈ P | q ∣ p + 2} =
      siftedCountDvd N z q := fun q => by
    rw [siftedCountDvd]
    congr 1
    ext p
    simp only [hP, mem_filter]
    tauto
  have hT : #{p ∈ P | IsTriple z y (p + 2)} =
      tripleCount N z y := by
    rw [tripleCount]
    congr 1
    ext p
    simp only [hP, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.isRough hzy⟩, h.2.2⟩⟩
  have hR : #{p ∈ P | IsP2 (p + 2)} ≤
      p2Count N := card_le_card fun p => by
    simp only [hP, mem_filter]
    tauto
  have hE : #{p ∈ P | HasSquare z y (p + 2)} ≤
      squareCount N z y := card_le_card fun p => by
    simp only [hP, mem_filter]
    tauto
  have hR' : (#{p ∈ P | IsP2 (p + 2)} : ℝ) ≤
      p2Count N := by exact_mod_cast hR
  have hE' : (#{p ∈ P | HasSquare z y (p + 2)} : ℝ) ≤
      squareCount N z y := by exact_mod_cast hE
  simp only [hSq, hT, hS] at hsum
  linarith

/-- The number of `p ≤ N` with `d ∣ p + 2` is at most `(N + 2) / d`. -/
theorem card_dvd_add_two_le (N d : ℕ) : #{p ∈ range (N + 1) | d ∣ p + 2} ≤ (N + 2) / d := by
  rw [← Nat.card_multiples]
  refine card_le_card_of_injOn (· + 1) (fun p hp => ?_) (add_left_injective 1).injOn
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- The count `E` is at most `(N + 2) * ∑ q, 1 / q ^ 2`. The sum is over the primes `q` with
`z ≤ q < y`. -/
theorem squareCount_le_sum (N : ℕ) (z y : ℝ) :
    (squareCount N z y : ℝ) ≤ (N + 2) * ∑ q ∈ primesBetween z y, 1 / (q : ℝ) ^ 2 := by
  classical
  have hsub : {p ∈ range (N + 1) | p.Prime ∧ HasSquare z y (p + 2)} ⊆
      (primesBetween z y).biUnion fun q => {p ∈ range (N + 1) | q ^ 2 ∣ p + 2} := by
    intro p hp
    obtain ⟨hpN, -, q, hq, hdvd⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hpN, hdvd⟩⟩
  have hnat : squareCount N z y ≤ ∑ q ∈ primesBetween z y, (N + 2) / q ^ 2 :=
    (card_le_card hsub).trans <| card_biUnion_le.trans <|
      sum_le_sum fun q _ => card_dvd_add_two_le N (q ^ 2)
  calc (squareCount N z y : ℝ)
      ≤ ∑ q ∈ primesBetween z y, (((N + 2) / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ q ∈ primesBetween z y, (N + 2) * (1 / (q : ℝ) ^ 2) := by
        refine sum_le_sum fun q _ => ?_
        rw [mul_one_div]
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := N + 2) (n := q ^ 2)
    _ = (N + 2) * ∑ q ∈ primesBetween z y, 1 / (q : ℝ) ^ 2 := by rw [mul_sum]

/-- The count `E` is at most `2 * (N + 2) / z`. -/
theorem squareCount_le (N : ℕ) {z : ℝ} (hz : 0 < z) (y : ℝ) :
    (squareCount N z y : ℝ) ≤ 2 * (N + 2) / z := by
  have hceil : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz
  have hsub : primesBetween z y ⊆ Ioo (⌈z⌉₊ - 1) ⌈y⌉₊ := by
    intro q hq
    obtain ⟨-, hzq, hqy⟩ := mem_primesBetween.mp hq
    have := Nat.ceil_le.mpr hzq
    exact mem_Ioo.mpr ⟨by omega, Nat.lt_ceil.mpr hqy⟩
  have hk : ((⌈z⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈z⌉₊ := by
    rw [Nat.cast_sub hceil]
    simp
  have hsum : ∑ q ∈ primesBetween z y, 1 / (q : ℝ) ^ 2 ≤ 2 / z :=
    calc ∑ q ∈ primesBetween z y, 1 / (q : ℝ) ^ 2
        ≤ ∑ q ∈ Ioo (⌈z⌉₊ - 1) ⌈y⌉₊, 1 / (q : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ q ∈ Ioo (⌈z⌉₊ - 1) ⌈y⌉₊, ((q : ℝ) ^ 2)⁻¹ := by simp only [one_div]
      _ ≤ 2 / ((⌈z⌉₊ - 1 : ℕ) + 1) := sum_Ioo_inv_sq_le _ _
      _ ≤ 2 / z := by
          rw [hk]
          gcongr
          exact Nat.le_ceil z
  calc (squareCount N z y : ℝ)
      ≤ (N + 2) * ∑ q ∈ primesBetween z y, 1 / (q : ℝ) ^ 2 := squareCount_le_sum N z y
    _ ≤ (N + 2) * (2 / z) := by gcongr
    _ = 2 * (N + 2) / z := by ring

end LeanSieve.Chen
