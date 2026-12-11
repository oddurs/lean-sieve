/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.SelbergSieve

/-!
# Roots of `n (n + 2)` modulo `d`

`rootCount d` is the number of `n < d` with `d ∣ n * (n + 2)`. The function is multiplicative
on coprime arguments, takes the value 1 at 2 and the value 2 at an odd prime. The number of
`n < N` with `d ∣ n * (n + 2)` differs from `rootCount d * N / d` by at most `rootCount d`.
-/

@[expose] public section

namespace LeanSieve.TwinPrimes

open Finset

/-- For a predicate with period `d`, a count over `n + d` splits off one full period. -/
theorem count_add_period {p : ℕ → Prop} [DecidablePred p] {d : ℕ} (hp : Function.Periodic p d)
    (n : ℕ) : Nat.count p (n + d) = Nat.count p n + Nat.count p d := by
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have h : #({x ∈ range d | p (n + x)}) = #((Ico n (n + d)).filter p) := by
    have hI : Ico n (n + d) = image (n + ·) (range d) := by
      rw [← Nat.Ico_zero_eq_range, Finset.image_add_left_Ico, add_zero]
    rw [hI, Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective n)]
  rw [h, Nat.filter_Ico_card_eq_of_periodic n d p hp, Nat.count_eq_card_filter_range]

/-- A count of a predicate with period `d` is a number of full periods plus a partial period. -/
theorem count_eq_of_periodic {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = N / d * Nat.count p d + Nat.count p (N % d) := by
  have key : ∀ q r, Nat.count p (r + q * d) = q * Nat.count p d + Nat.count p r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [add_mul, one_mul, ← add_assoc, count_add_period hp, ih]; ring
  conv_lhs => rw [← Nat.mod_add_div' N d]
  exact key _ _

/-- The number of `n < d` with `d ∣ n * (n + 2)`. -/
def rootCount (d : ℕ) : ℕ := Nat.count (fun n => d ∣ n * (n + 2)) d

theorem periodic_dvd_value (d : ℕ) : Function.Periodic (fun n => d ∣ n * (n + 2)) d := by
  intro n
  simp only [eq_iff_iff]
  have : (n + d) * (n + d + 2) = n * (n + 2) + d * (2 * n + d + 2) := by ring
  rw [this, Nat.dvd_add_left (Dvd.intro _ rfl)]

/-- The number of `n < N` with `d ∣ n * (n + 2)` differs from `rootCount d * N / d` by at most
`rootCount d`. -/
theorem abs_count_sub_le (d N : ℕ) (hd : d ≠ 0) :
    |(Nat.count (fun n => d ∣ n * (n + 2)) N : ℝ) - rootCount d * N / d| ≤ rootCount d := by
  have hd' : (0 : ℝ) < d := by positivity
  rw [count_eq_of_periodic (periodic_dvd_value d) N]
  have h1 : Nat.count (fun n => d ∣ n * (n + 2)) (N % d) ≤ rootCount d :=
    Nat.count_monotone _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hd)).le
  have h1' : (Nat.count (fun n => d ∣ n * (n + 2)) (N % d) : ℝ) ≤ rootCount d := by
    exact_mod_cast h1
  have h2 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
  have h3 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.sub_one_lt_floor _
  have h0 : (0 : ℝ) ≤ rootCount d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ Nat.count (fun n => d ∣ n * (n + 2)) (N % d) := Nat.cast_nonneg _
  rw [rootCount] at *
  push_cast
  rw [abs_le]
  constructor <;> rw [mul_div_assoc] <;> nlinarith

theorem rootCount_two : rootCount 2 = 1 := by decide

theorem rootCount_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : rootCount p = 2 := by
  have h3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  rw [rootCount, Nat.count_eq_card_filter_range]
  have : (range p).filter (fun n => p ∣ n * (n + 2)) = {0, p - 2} := by
    ext n
    simp only [mem_filter, mem_range, hp.dvd_mul, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hn, h | h⟩
      · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hn)
      · right
        obtain ⟨k, hk⟩ := h
        have : k = 1 := by nlinarith
        subst this
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl (dvd_zero _)⟩
      · exact ⟨by omega, Or.inr ⟨1, by omega⟩⟩
  rw [this, card_pair (by omega)]

theorem rootCount_eq_card_zmod (d : ℕ) [NeZero d] :
    rootCount d = #{a : ZMod d | a * (a + 2) = 0} := by
  rw [rootCount, Nat.count_eq_card_filter_range]
  refine Finset.card_bij' (fun n _ => (n : ZMod d)) (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_filter, mem_univ, true_and]
    have := (ZMod.natCast_eq_zero_iff (n * (n + 2)) d).mpr hn.2
    simpa using this
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt a, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using ha
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    exact ZMod.val_cast_of_lt hn.1
  · intro a _
    exact ZMod.natCast_zmod_val a

/-- The root count is multiplicative on coprime arguments. -/
theorem rootCount_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    rootCount (m * n) = rootCount m * rootCount n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [rootCount_eq_card_zmod, rootCount_eq_card_zmod, rootCount_eq_card_zmod, ← card_product]
  let e := ZMod.chineseRemainder h
  refine Finset.card_bij' (fun a _ => e a) (fun x _ => e.symm x) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have := congrArg e ha
    simp only [map_mul, map_add, map_ofNat, map_zero, Prod.ext_iff] at this
    simpa [mem_product] using this
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_univ, true_and]
    apply e.injective
    simp only [map_mul, map_add, map_ofNat, map_zero, RingEquiv.apply_symm_apply]
    exact Prod.ext hx.1 hx.2
  · intro a _; simp
  · intro x _; simp

/-- For squarefree `d`, the root count is a product over the prime factors of `d`. -/
theorem rootCount_eq_prod {d : ℕ} (hd : Squarefree d) :
    rootCount d = ∏ p ∈ d.primeFactors, if p = 2 then 1 else 2 := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      rootCount (∏ p ∈ s, p) = ∏ p ∈ s, if p = 2 then 1 else 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [rootCount]
    | insert a s ha ih =>
      intro hs
      have hap : a.Prime := hs a (mem_insert_self _ _)
      have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
      rw [prod_insert ha, prod_insert ha, rootCount_mul hap.ne_zero
        (prod_ne_zero_iff.mpr fun p hp => (hs' p hp).ne_zero)
        (Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hap (hs' p hp)).mpr fun h => ha (h ▸ hp)), ih hs']
      congr 1
      split_ifs with h
      · rw [h, rootCount_two]
      · exact rootCount_prime hap h
  have := key d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  rwa [Nat.prod_primeFactors_of_squarefree hd] at this

end LeanSieve.TwinPrimes
