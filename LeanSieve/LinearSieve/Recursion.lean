/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.BetaSieve

/-!
# The recursion of the boundary sums on the largest prime

`boundarySum upper P g D β m` is a sum over the primes `p ∣ P` and the divisors `a` of the
product of the larger primes of `P`, with `m` prime factors. This file removes the largest
prime `r` of `a`.

## Main results

* `isBetaSieveDivisor_mul_prime_of_lt`: let all primes of `b` be below the prime `r`. Then
  `b * r` is a beta sieve divisor to level `D` if and only if `b` is a beta sieve divisor of
  the other sieve to level `D / r`, and `r ^ (β + 1) < D` for the upper sieve.
* `isBetaSieveStoppedPair_mul_prime_of_lt`: the same for a stopped pair.
* `boundarySum_succ`: `boundarySum upper P g D β (m + 1)` is the sum of
  `g r * boundarySum (!upper) P_r g (D / r) β m` over the primes `r ∣ P`. Here `P_r` is the
  product of the primes of `P` below `r`. For the upper sieve the sum has the primes with
  `r ^ (β + 1) < D` only.

In the notation of the sources, with `β = 2`, the last result is
`T_n (D, z) = ∑ g p * T_(n-1) (D / p, p)` for `n ≥ 2`. The sum is over the primes `p < z` of
the sieve, and for odd `n` over the primes with `p ^ 3 < D` only.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452, Section 2.4, defines `T_n (D, z)`. That text does not
write the recursion. That text uses the recursion in the proof of its lemma on `T_n (D, z)`,
with a reference to Theorem 9.5 of M. B. Nathanson, *Additive Number Theory: The Classical
Bases*. This project did not read that book. The proof here was written for this project.
The proof reads the recursion from the definition: the conditions on `p_2, …, p_n` with
level `D` are the conditions on a sequence of length `n - 1` with level `D / p_1`.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Finset Nat

/-! ### The largest prime of a beta sieve divisor -/

/-- The prime factors of `b * r` when all primes of `b` are below the prime `r`. -/
theorem primeFactors_mul_prime_of_lt {b r : ℕ} (hb : b ≠ 0) (hr : r.Prime)
    (hlt : ∀ q ∈ b.primeFactors, q < r) :
    r ∉ b.primeFactors ∧ b.Coprime r ∧ (b * r).primeFactors = insert r b.primeFactors := by
  have hnm : r ∉ b.primeFactors := fun hm => lt_irrefl r (hlt r hm)
  have hcop : b.Coprime r := (hr.coprime_iff_not_dvd.2 fun hd =>
    hnm (Nat.mem_primeFactors.2 ⟨hr, hd, hb⟩)).symm
  refine ⟨hnm, hcop, ?_⟩
  rw [hcop.primeFactors_mul, hr.primeFactors, union_comm, singleton_union]

/-- The parity of the count changes when the count grows by one. -/
theorem ite_even_odd_succ (upper : Bool) (c : ℕ) :
    (if upper then Even (c + 1) else Odd (c + 1)) ↔ if !upper then Even c else Odd c := by
  cases upper <;> simp [Nat.even_add_one, Nat.odd_add_one]

/-- Remove the largest prime of a beta sieve divisor. The sieve changes between upper and
lower, and the level changes from `D` to `D / r`. -/
theorem isBetaSieveDivisor_mul_prime_of_lt {upper : Bool} {D β : ℝ} {b r : ℕ}
    (hb : Squarefree b) (hr : r.Prime) (hlt : ∀ q ∈ b.primeFactors, q < r) :
    IsBetaSieveDivisor upper D β (b * r) ↔
      IsBetaSieveDivisor (!upper) (D / r) β b ∧ (upper = true → (r : ℝ) ^ (β + 1) < D) := by
  obtain ⟨hnm, hcop, hpf⟩ := primeFactors_mul_prime_of_lt hb.ne_zero hr hlt
  have hsq : Squarefree (b * r) := Nat.squarefree_mul_iff.2 ⟨hcop, hb, hr.squarefree⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hflt_r : (insert r b.primeFactors).filter (r < ·) = ∅ := by
    refine filter_eq_empty_iff.2 fun q hq => ?_
    rcases mem_insert.1 hq with rfl | hq
    · exact lt_irrefl _
    · exact (hlt q hq).not_gt
  have hkey : ∀ q ∈ b.primeFactors,
      ((if upper then Even ((insert r b.primeFactors).filter (q < ·)).card
          else Odd ((insert r b.primeFactors).filter (q < ·)).card) →
        (∏ x ∈ (insert r b.primeFactors).filter (q < ·), (x : ℝ)) * (q : ℝ) ^ (β + 1) < D) ↔
      ((if !upper then Even (b.primeFactors.filter (q < ·)).card
          else Odd (b.primeFactors.filter (q < ·)).card) →
        (∏ x ∈ b.primeFactors.filter (q < ·), (x : ℝ)) * (q : ℝ) ^ (β + 1) < D / r) := by
    intro q hq
    have hnm' : r ∉ b.primeFactors.filter (q < ·) := fun h => hnm (mem_filter.1 h).1
    have hins : (insert r b.primeFactors).filter (q < ·) =
        insert r (b.primeFactors.filter (q < ·)) := by simp [filter_insert, hlt q hq]
    rw [hins, card_insert_of_notMem hnm', prod_insert hnm', lt_div_iff₀ hr0]
    refine imp_congr (ite_even_odd_succ upper _) ?_
    rw [show (r : ℝ) * (∏ x ∈ b.primeFactors.filter (q < ·), (x : ℝ)) * (q : ℝ) ^ (β + 1) =
      (∏ x ∈ b.primeFactors.filter (q < ·), (x : ℝ)) * (q : ℝ) ^ (β + 1) * r by ring]
  have hr_part : ((if upper then Even (∅ : Finset ℕ).card else Odd (∅ : Finset ℕ).card) →
      (∏ x ∈ (∅ : Finset ℕ), (x : ℝ)) * (r : ℝ) ^ (β + 1) < D) ↔
      (upper = true → (r : ℝ) ^ (β + 1) < D) := by
    cases upper <;> simp
  simp only [isBetaSieveDivisor_iff, hsq, hb, true_and, hpf, forall_mem_insert]
  rw [hflt_r, hr_part]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun q hq => (hkey q hq).1 (h2 q hq), h1⟩,
    fun ⟨h1, h2⟩ => ⟨h2, fun q hq => (hkey q hq).2 (h1 q hq)⟩⟩

/-- Remove the largest prime of the divisor of a stopped pair. -/
theorem isBetaSieveStoppedPair_mul_prime_of_lt {upper : Bool} {D β : ℝ} {b r : ℕ}
    (hb : Squarefree b) (hr : r.Prime) (hlt : ∀ q ∈ b.primeFactors, q < r) (p : ℕ) :
    IsBetaSieveStoppedPair upper D β (b * r) p ↔
      IsBetaSieveStoppedPair (!upper) (D / r) β b p ∧
        (upper = true → (r : ℝ) ^ (β + 1) < D) := by
  obtain ⟨hnm, -, hpf⟩ := primeFactors_mul_prime_of_lt hb.ne_zero hr hlt
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  simp only [isBetaSieveStoppedPair_iff]
  rw [isBetaSieveDivisor_mul_prime_of_lt hb hr hlt, hpf, card_insert_of_notMem hnm,
    ite_even_odd_succ, Nat.cast_mul, div_le_iff₀ hr0,
    show (b : ℝ) * r * (p : ℝ) ^ (β + 1) = b * (p : ℝ) ^ (β + 1) * r by ring]
  tauto

/-! ### The divisors of a product of primes, by the largest prime -/

/-- The divisors of `m * p` for a prime `p` that does not divide `m`. -/
theorem sum_divisors_mul_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m)
    (F : ℕ → ℝ) :
    ∑ d ∈ (m * p).divisors, F d = ∑ a ∈ m.divisors, F a + ∑ a ∈ m.divisors, F (a * p) := by
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.2 hpm).symm
  have hunion : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d
    simp only [Nat.mem_divisors, mem_union, mem_image]
    constructor
    · rintro ⟨hd, -⟩
      by_cases hpd : p ∣ d
      · obtain ⟨a, rfl⟩ := hpd
        rw [mul_comm p a] at hd ⊢
        exact Or.inr ⟨a, ⟨(Nat.mul_dvd_mul_iff_right hp.pos).1 hd, hm⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.2 hpd).symm.dvd_of_dvd_mul_right hd, hm⟩
    · rintro (⟨hd, -⟩ | ⟨a, ⟨ha, -⟩, rfl⟩)
      · exact ⟨hd.trans (dvd_mul_right m p), mul_ne_zero hm hp.ne_zero⟩
      · exact ⟨mul_dvd_mul_right ha p, mul_ne_zero hm hp.ne_zero⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (· * p)) :=
    disjoint_left.2 fun d hd himg => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 himg
      exact hpm ((dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hd))
  rw [hunion, sum_union hdisj,
    sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h]

/-- A sum over the divisors of a product of primes, split by the largest prime of the
divisor. -/
theorem sum_divisors_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (F : ℕ → ℝ) :
    ∑ a ∈ (∏ q ∈ T, q).divisors, F a =
      F 1 + ∑ r ∈ T, ∑ b ∈ (∏ q ∈ T with q < r, q).divisors, F (b * r) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert t T hlt ih =>
    have ht : t.Prime := hT t (mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have htn : t ∉ T := fun h => lt_irrefl t (hlt t h)
    have hN : ∏ q ∈ T, q ≠ 0 := prod_ne_zero_iff.2 fun q hq => (hT' q hq).ne_zero
    have hnd : ¬ t ∣ ∏ q ∈ T, q := fun h => by
      obtain ⟨q, hq, hd⟩ := (ht.prime.dvd_finsetProd_iff _).1 h
      exact (hlt q hq).ne' ((Nat.prime_dvd_prime_iff_eq ht (hT' q hq)).1 hd)
    have h1 : (insert t T).filter (· < t) = T := by
      simp [filter_insert, filter_true_of_mem hlt]
    have h2 : ∀ r ∈ T, (insert t T).filter (· < r) = T.filter (· < r) := fun r hr => by
      simp [filter_insert, (hlt r hr).not_gt]
    have h3 : ∑ r ∈ T, ∑ b ∈ (∏ q ∈ insert t T with q < r, q).divisors, F (b * r) =
        ∑ r ∈ T, ∑ b ∈ (∏ q ∈ T with q < r, q).divisors, F (b * r) :=
      sum_congr rfl fun r hr => by rw [h2 r hr]
    rw [prod_insert htn, mul_comm, sum_divisors_mul_prime hN ht hnd, ih hT', sum_insert htn,
      h1, h3]
    ring

/-! ### The recursion -/

/-- The recursion of the boundary sums on the largest prime. `P_r` is the product of the
primes of `P` below `r`. The sieve on the right is the other sieve, and its level is
`D / r`. For the upper sieve the sum has the primes with `r ^ (β + 1) < D` only. -/
theorem boundarySum_succ {upper : Bool} {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    (hg : IsMultiplicativeOnDivisors P g) (D β : ℝ) (m : ℕ) :
    boundarySum upper P g D β (m + 1) =
      ∑ r ∈ P.primeFactors.filter (fun r : ℕ => upper = true → (r : ℝ) ^ (β + 1) < D),
        g r * boundarySum (!upper) (∏ q ∈ P.primeFactors with q < r, q) g (D / r) β m := by
  -- The inner sum for the primes `p < r`.
  set I : ℕ → ℕ → ℝ := fun p r =>
    ∑ b ∈ (∏ q ∈ (P.primeFactors.filter (p < ·)).filter (· < r), q).divisors with
      IsBetaSieveStoppedPair (!upper) (D / r) β b p ∧ b.primeFactors.card = m, g b
  have hI : ∀ p r, I p r =
      ∑ b ∈ (∏ q ∈ (P.primeFactors.filter (p < ·)).filter (· < r), q).divisors with
        IsBetaSieveStoppedPair (!upper) (D / r) β b p ∧ b.primeFactors.card = m, g b :=
    fun _ _ => rfl
  have hprime : ∀ q ∈ P.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hdvdP : ∀ T : Finset ℕ, T ⊆ P.primeFactors → ∏ q ∈ T, q ∣ P := fun T hT =>
    (prod_dvd_prod_of_subset _ _ _ hT).trans (Nat.prod_primeFactors_of_squarefree hP).dvd
  -- Step A: split the divisor `a` of the left side by its largest prime.
  have hA : ∀ p ∈ P.primeFactors,
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = m + 1, g a =
      ∑ r ∈ P.primeFactors.filter (p < ·),
        if upper = true → (r : ℝ) ^ (β + 1) < D then g r * I p r else 0 := by
    intro p _
    have hTprime : ∀ q ∈ P.primeFactors.filter (p < ·), q.Prime := fun q hq =>
      hprime q (mem_filter.1 hq).1
    rw [sum_filter, sum_divisors_prod_primes _ hTprime,
      ite_eq_right_of_eq_false _ _ (by simp), zero_add]
    refine sum_congr rfl fun r hr => ?_
    have hrP : r ∈ P.primeFactors := (mem_filter.1 hr).1
    have hrp : r.Prime := hprime r hrP
    have hb : ∀ b ∈ (∏ q ∈ (P.primeFactors.filter (p < ·)).filter (· < r), q).divisors,
        b ∣ P ∧ Squarefree b ∧ ∀ q ∈ b.primeFactors, q < r := by
      intro b hb
      have hbQ := Nat.dvd_of_mem_divisors hb
      have hbP : b ∣ P := hbQ.trans (hdvdP _ fun q hq => (mem_filter.1 (mem_filter.1 hq).1).1)
      refine ⟨hbP, hP.squarefree_of_dvd hbP, fun q hq => ?_⟩
      have hq' : q ∈ (∏ q ∈ (P.primeFactors.filter (p < ·)).filter (· < r), q).primeFactors :=
        Nat.primeFactors_mono hbQ (Nat.ne_zero_of_mem_divisors hb) hq
      rw [Nat.primeFactors_prod fun q hq => hTprime q (mem_filter.1 hq).1] at hq'
      exact (mem_filter.1 hq').2
    have hterm : ∀ b ∈ (∏ q ∈ (P.primeFactors.filter (p < ·)).filter (· < r), q).divisors,
        (if IsBetaSieveStoppedPair upper D β (b * r) p ∧ (b * r).primeFactors.card = m + 1
          then g (b * r) else 0) =
        if upper = true → (r : ℝ) ^ (β + 1) < D then
          g r * (if IsBetaSieveStoppedPair (!upper) (D / r) β b p ∧ b.primeFactors.card = m
            then g b else 0)
        else 0 := by
      intro b hbm
      obtain ⟨hbP, hbsq, hblt⟩ := hb b hbm
      obtain ⟨hnm, hcop, hpf⟩ := primeFactors_mul_prime_of_lt hbsq.ne_zero hrp hblt
      simp only [isBetaSieveStoppedPair_mul_prime_of_lt hbsq hrp hblt, hpf,
        card_insert_of_notMem hnm, Nat.add_right_cancel_iff,
        hg.2 hbP (Nat.dvd_of_mem_primeFactors hrP) hcop]
      split_ifs <;> first | ring1 | tauto
    rw [sum_congr rfl hterm]
    split_ifs
    · rw [← mul_sum, hI, sum_filter]
    · exact sum_const_zero
  -- Step B: the boundary sum of the right side in terms of `I`.
  have hB : ∀ r ∈ P.primeFactors,
      boundarySum (!upper) (∏ q ∈ P.primeFactors with q < r, q) g (D / r) β m =
        ∑ p ∈ P.primeFactors.filter (· < r),
          g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) * I p r := by
    intro r _
    have hQ : (∏ q ∈ P.primeFactors with q < r, q).primeFactors = P.primeFactors.filter (· < r) :=
      Nat.primeFactors_prod fun q hq => hprime q (mem_filter.1 hq).1
    rw [boundarySum, hQ]
    refine sum_congr rfl fun p hp => ?_
    have hpr : p < r := (mem_filter.1 hp).2
    have h1 : (P.primeFactors.filter (· < r)).filter (· < p) = P.primeFactors.filter (· < p) := by
      rw [filter_filter]
      exact filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨h.trans hpr, h⟩⟩
    rw [h1, hI, filter_comm]
  rw [boundarySum]
  calc ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
        ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = m + 1, g a
      = ∑ p ∈ P.primeFactors, ∑ r ∈ P.primeFactors,
          if p < r then
            if upper = true → (r : ℝ) ^ (β + 1) < D then
              g r * (g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) * I p r)
            else 0
          else 0 :=
        sum_congr rfl fun p hp => by
          rw [hA p hp, sum_filter, mul_sum]
          exact sum_congr rfl fun r _ => by split_ifs <;> ring1
    _ = ∑ r ∈ P.primeFactors, ∑ p ∈ P.primeFactors,
          if p < r then
            if upper = true → (r : ℝ) ^ (β + 1) < D then
              g r * (g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) * I p r)
            else 0
          else 0 := sum_comm
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun r hr => ?_
        rw [hB r hr, sum_filter, mul_sum]
        split_ifs with hc
        · exact sum_congr rfl fun p _ => by split_ifs <;> ring1
        · exact sum_eq_zero fun p _ => by split_ifs <;> rfl

end LeanSieve.LinearSieve
