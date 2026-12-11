/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.LinearSieve
public import LeanSieve.Chen.MainTerm
public import PrimeNumberTheoremAnd.IEANTN.Mertens

/-!
# The sieve for the shifted primes has dimension 1

The density of `shiftedPrimeSieve` at an odd prime `p` is `1 / (p - 1)`. This file proves the
dimension hypothesis of `Challenge.LinearSieve` for that sieve.

* `prod_inv_one_sub_inv_le`: Mertens' third theorem for an interval. For `2 ≤ x ≤ y` the
  product of `(1 - 1 / p)⁻¹` over primes `x < p ≤ y` is at most
  `(log y / log x) * exp (C / log x)`.
* `prod_inv_one_sub_shift_le`: for `2 ≤ w ≤ y` the product of `(1 - 1 / (p - 1))⁻¹` over odd
  primes `w ≤ p < y` is at most `(log y / log w) * (1 + L / log w)`.
* `shiftedPrimeSieve_dimension_one`: the same bound in the form of `Challenge.LinearSieve`.
* `linearSieve_shiftedPrimeSieve`: if `Challenge.LinearSieve` holds, then its two bounds hold
  for `siftedCountDvd N z q` with the main term `X * mainProduct z`.
* `abs_mainProduct_sub_le`: for `2 < z`, `mainProduct z` differs from
  `2 * exp (-γ) * twinProduct z / log z` by at most `C / (log z) ^ 2`.
* `mainProduct_ge`: for `2 < z`, `exp (-γ) / log z - C / (log z) ^ 2 ≤ mainProduct z`.

This file does not define the twin prime constant as an infinite product. It does not prove
that `twinProduct z` converges.

## The argument

The error term `Mertens.E₃` of Mertens' third theorem has `|E₃ x| ≤ C / log x` for `x ≥ 2`.
That is `Mertens.E₃.abs_le` of the PrimeNumberTheoremAnd project. The difference of the
theorem at `y` and at `x` gives the bound for the interval.

For an odd prime `p`, `(1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2)))`, and the
second factor is at most `exp (3 / p ^ 2)`. The sum of `3 / p ^ 2` over `p ≥ w` is at most
`6 / w`.

An odd prime `p ≥ w` is above `x = max 2 (2 * w / 3)`. The interval theorem is used with this
`x`, and `log w ≤ log x + 1 / 2`.

The primes below `z` are the primes up to `n = ⌈z⌉₊ - 1`. Mertens' third theorem at `n` and
`log n ≤ log z ≤ log n + 1 / 2` give the size of the main term.
-/

public section

namespace LeanSieve.Chen

open Finset Real

/-- `exp t ≤ 1 + t * exp T` for `0 ≤ t ≤ T`. -/
theorem exp_le_one_add_mul_exp {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    exp t ≤ 1 + t * exp T := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  have := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hT) ht
  linarith

/-- **Mertens' third theorem for an interval.** For `2 ≤ x ≤ y`, the product of
`(1 - 1 / p)⁻¹` over a set of primes `p` with `x < p ≤ y` is at most
`(log y / log x) * exp (C / log x)`. -/
theorem prod_inv_one_sub_inv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y) →
      ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤ log y / log x * exp (C / log x) := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  refine ⟨2 * |C|, by positivity, fun x y hx hxy s hs => ?_⟩
  have hlx : 0 < log x := log_pos (by linarith)
  have hly : 0 < log y := log_pos (by linarith)
  have hlxy : log x ≤ log y := log_le_log (by linarith) hxy
  have hTsub : {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime} ⊆ {p ∈ Ioc 0 ⌊y⌋₊ | p.Prime} := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor hxy)⟩, hp.2⟩
  have hsub : s ⊆ {p ∈ Ioc 0 ⌊y⌋₊ | p.Prime} \ {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime} := by
    intro p hp
    obtain ⟨hpp, hxp, hpy⟩ := hs p hp
    simp only [mem_sdiff, mem_filter, mem_Ioc]
    refine ⟨⟨⟨hpp.pos, Nat.le_floor hpy⟩, hpp⟩, fun h => ?_⟩
    have : (p : ℝ) ≤ x := (Nat.cast_le.mpr h.1.2).trans (Nat.floor_le (by linarith))
    linarith
  have hterm : ∀ p : ℕ, p.Prime → 0 < 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h3 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    have h4 : 0 < 1 / (p : ℝ) := by positivity
    constructor <;> linarith
  have hnn : ∀ p ∈ {p ∈ Ioc 0 ⌊y⌋₊ | p.Prime} \ {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime},
      0 ≤ -log (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have := log_nonpos (hterm p hpp).1.le (hterm p hpp).2
    linarith
  have hE : ∀ t : ℝ, ∑ p ∈ Ioc 0 ⌊t⌋₊ with p.Prime, log (1 - 1 / (p : ℝ)) =
      Mertens.E₃ t - log (log t) - eulerMascheroniConstant := by
    intro t
    rw [Mertens.E₃]
    ring
  have hsum : ∑ p ∈ {p ∈ Ioc 0 ⌊y⌋₊ | p.Prime} \ {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime},
      -log (1 - 1 / (p : ℝ)) =
        log (log y) - log (log x) + Mertens.E₃ x - Mertens.E₃ y := by
    have := sum_sdiff hTsub (f := fun p : ℕ => log (1 - 1 / (p : ℝ)))
    rw [hE, hE] at this
    rw [sum_neg_distrib]
    linarith
  have h1 : Mertens.E₃ x ≤ |C| / log x :=
    (le_abs_self _).trans ((hC x hx).trans (div_le_div_of_nonneg_right (le_abs_self C) hlx.le))
  have h2 : -Mertens.E₃ y ≤ |C| / log x :=
    (neg_le_abs _).trans ((hC y (hx.trans hxy)).trans
      ((div_le_div_of_nonneg_right (le_abs_self C) hly.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg C) hlx hlxy)))
  calc ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹
      = exp (∑ p ∈ s, -log (1 - 1 / (p : ℝ))) := by
        rw [exp_sum]
        refine prod_congr rfl fun p hp => ?_
        rw [exp_neg, exp_log (hterm p (hs p hp).1).1]
    _ ≤ exp (∑ p ∈ {p ∈ Ioc 0 ⌊y⌋₊ | p.Prime} \ {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime},
          -log (1 - 1 / (p : ℝ))) :=
        exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn p hp)
    _ ≤ exp (log (log y) - log (log x) + 2 * |C| / log x) := by
        rw [hsum]
        refine exp_le_exp.mpr ?_
        have : 2 * |C| / log x = |C| / log x + |C| / log x := by ring
        linarith
    _ = log y / log x * exp (2 * |C| / log x) := by
        rw [exp_add, exp_sub, exp_log hly, exp_log hlx]

/-- The sum of `1 / p ^ 2` over a set of natural numbers `p ≥ w` is at most `2 / w`. -/
theorem sum_inv_sq_le_two_div {w : ℝ} (hw : 0 < w) (s : Finset ℕ) (hs : ∀ p ∈ s, w ≤ p) :
    ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / w := by
  have hceil : 0 < ⌈w⌉₊ := Nat.ceil_pos.mpr hw
  have hsub : s ⊆ Ioo (⌈w⌉₊ - 1) (s.sup id + 1) := by
    intro p hp
    have h1 := Nat.ceil_le.mpr (hs p hp)
    have h2 : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hk : ((⌈w⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈w⌉₊ := by
    rw [Nat.cast_sub hceil]
    simp
  calc ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ p ∈ Ioo (⌈w⌉₊ - 1) (s.sup id + 1), ((p : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 / ((⌈w⌉₊ - 1 : ℕ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / w := by
        rw [hk]
        gcongr
        exact Nat.le_ceil w

/-- For a natural number `p ≥ 3`, the factor `(1 - 1 / (p - 1))⁻¹` is at most
`(1 - 1 / p)⁻¹ * exp (3 / p ^ 2)`. -/
theorem inv_one_sub_shift_le {p : ℕ} (hp : 3 ≤ p) :
    (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ (1 - 1 / (p : ℝ))⁻¹ * exp (3 * ((p : ℝ) ^ 2)⁻¹) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have heq : (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (1 - 1 / (p : ℝ))⁻¹ * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have h4 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp
      ring
    have h5 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp
    rw [h4, h5, inv_div, inv_div]
    field_simp
    ring
  have hle : 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((p : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have hinv : 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]
    linarith
  rw [heq]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (3 * ((p : ℝ) ^ 2)⁻¹)]) hinv

/-- **The density `1 / (p - 1)` has dimension 1.** For `2 ≤ w ≤ y`, the product of
`(1 - 1 / (p - 1))⁻¹` over a set of odd primes `p` with `w ≤ p < y` is at most
`(log y / log w) * (1 + L / log w)`. The constant `L` is absolute. -/
theorem prod_inv_one_sub_shift_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w y : ℝ, 2 ≤ w → w ≤ y → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ w ≤ p ∧ (p : ℝ) < y) →
      ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log y / log w * (1 + L / log w) := by
  obtain ⟨C, hC0, hC⟩ := prod_inv_one_sub_inv_le
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(7 + 2 * C) * exp ((7 + 2 * C) / log 2), by positivity, fun w y hw hwy s hs => ?_⟩
  have hlw : 0 < log w := log_pos (by linarith)
  have hly : 0 ≤ log y := log_nonneg (by linarith)
  have h3 : ∀ p ∈ s, 3 ≤ p := fun p hp =>
    lt_of_le_of_ne (hs p hp).1.two_le (Ne.symm (hs p hp).2.1)
  -- The interval theorem is used at `x`.
  set x : ℝ := max 2 (2 * w / 3) with hx
  have hx2 : 2 ≤ x := le_max_left _ _
  have hxy : x ≤ y := max_le (hw.trans hwy) (by linarith)
  have hwx : w ≤ 3 / 2 * x := by
    have := le_max_right 2 (2 * w / 3)
    linarith
  have hxw : x ≤ w := max_le hw (by linarith)
  have hlx : 0 < log x := log_pos (by linarith)
  have hlx2 : log 2 ≤ log x := log_le_log two_pos hx2
  have hlxw : log x ≤ log w := log_le_log (by linarith) hxw
  have hlwx : log w ≤ log x + 1 / 2 := by
    have h := log_le_log (by linarith) hwx
    rw [log_mul (by norm_num) (by linarith)] at h
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hhalf : 1 / 2 ≤ log x := by
    have := log_two_gt_d9
    linarith
  have hsx : ∀ p ∈ s, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
    intro p hp
    obtain ⟨hpp, -, hwp, hpy⟩ := hs p hp
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3 p hp
    exact ⟨hpp, max_lt (by linarith) (by linarith), hpy.le⟩
  -- The three factors of the bound, each in terms of `u = 1 / log w`.
  have hA : ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤ log y / log x * exp (C / log x) := hC x y hx2 hxy s hsx
  have hB : ∑ p ∈ s, 3 * ((p : ℝ) ^ 2)⁻¹ ≤ 6 / log w := by
    rw [← mul_sum]
    have h := sum_inv_sq_le_two_div (by linarith : 0 < w) s fun p hp => (hs p hp).2.2.1
    have h' : 2 / w ≤ 2 / log w :=
      div_le_div_of_nonneg_left zero_le_two hlw (log_le_self (by linarith))
    have : 6 / log w = 3 * (2 / log w) := by ring
    rw [this]
    linarith
  have hD : log y / log x ≤ log y / log w * exp (1 / log w) := by
    have h : 1 / log x ≤ 1 / log w * (1 + 1 / log w) := by
      rw [div_le_iff₀ hlx]
      have : 1 / log w * (1 + 1 / log w) * log x = (log x * log w + log x) / log w ^ 2 := by
        field_simp
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    calc log y / log x = log y * (1 / log x) := by ring
      _ ≤ log y * (1 / log w * (1 + 1 / log w)) := mul_le_mul_of_nonneg_left h hly
      _ ≤ log y * (1 / log w * exp (1 / log w)) := by
          gcongr
          linarith [add_one_le_exp (1 / log w)]
      _ = log y / log w * exp (1 / log w) := by ring
  have hE : exp (C / log x) ≤ exp (2 * C / log w) := by
    refine exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hlx hlw]
    nlinarith
  have hK : exp ((7 + 2 * C) / log w) ≤
      1 + (7 + 2 * C) * exp ((7 + 2 * C) / log 2) / log w := by
    have h := exp_le_one_add_mul_exp (t := (7 + 2 * C) / log w) (T := (7 + 2 * C) / log 2)
      (by positivity) (div_le_div_of_nonneg_left (by positivity) hlog2 (hlx2.trans hlxw))
    calc exp ((7 + 2 * C) / log w)
        ≤ 1 + (7 + 2 * C) / log w * exp ((7 + 2 * C) / log 2) := h
      _ = 1 + (7 + 2 * C) * exp ((7 + 2 * C) / log 2) / log w := by ring
  calc ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹
      ≤ ∏ p ∈ s, ((1 - 1 / (p : ℝ))⁻¹ * exp (3 * ((p : ℝ) ^ 2)⁻¹)) := by
        refine prod_le_prod₀ (fun p hp => ?_) fun p hp => inv_one_sub_shift_le (h3 p hp)
        have : (3 : ℝ) ≤ p := by exact_mod_cast h3 p hp
        exact inv_nonneg.mpr (mainProduct_factor_pos this).le
    _ = (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) * exp (∑ p ∈ s, 3 * ((p : ℝ) ^ 2)⁻¹) := by
        rw [prod_mul_distrib, exp_sum]
    _ ≤ log y / log x * exp (C / log x) * exp (6 / log w) := by
        gcongr
    _ ≤ log y / log w * exp (1 / log w) * exp (2 * C / log w) * exp (6 / log w) := by
        gcongr
    _ = log y / log w * exp ((7 + 2 * C) / log w) := by
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        congr 2
        ring
    _ ≤ log y / log w * (1 + (7 + 2 * C) * exp ((7 + 2 * C) / log 2) / log w) :=
        mul_le_mul_of_nonneg_left hK (div_nonneg hly hlw.le)

/-- **The sieve for the shifted primes has dimension 1.** This is the dimension hypothesis of
`Challenge.LinearSieve` for `shiftedPrimeSieve`. The constant `L` does not depend on `N`, `z`,
`q` or `X`. -/
theorem shiftedPrimeSieve_dimension_one :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) (z : ℝ) (q : ℕ) (X : ℝ) (w y : ℝ), 2 ≤ w → w ≤ y →
      ∏ p ∈ (shiftedPrimeSieve N z q X).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
        (1 - (shiftedPrimeSieve N z q X).nu p)⁻¹ ≤
      log y / log w * (1 + L / log w) := by
  obtain ⟨L, hL0, hL⟩ := prod_inv_one_sub_shift_le
  refine ⟨L, hL0, fun N z q X w y hw hwy => ?_⟩
  have hcongr : ∀ p ∈ (shiftedPrimeSieve N z q X).prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
      (1 - (shiftedPrimeSieve N z q X).nu p)⁻¹ = (1 - 1 / ((p : ℝ) - 1))⁻¹ := fun p hp => by
    rw [nu_shiftedPrimeSieve_of_mem_primeFactors N z q X (mem_filter.mp hp).1]
  rw [prod_congr rfl hcongr]
  refine hL w y hw hwy _ fun p hp => ?_
  obtain ⟨hp, hwp, hpy⟩ := mem_filter.mp hp
  rw [shiftedPrimeSieve_prodPrimes, primeFactors_oddPrimorial] at hp
  obtain ⟨hpp, h2, -⟩ := mem_primesBetween_three.mp hp
  exact ⟨hpp, h2, hwp, hpy⟩

/-- **The linear sieve for the shifted primes.** If `Challenge.LinearSieve` holds, then its two
bounds hold for the count `siftedCountDvd N z q`, with the main term `X * mainProduct z` and
the remainder of `shiftedPrimeSieve N z q X`. The constant `C` depends on `F` and `f` only.
With `q = 1` the count is `siftedCount N z`. -/
theorem linearSieve_shiftedPrimeSieve (h : Challenge.LinearSieve) {F f : ℝ → ℝ}
    (hFf : Challenge.IsLinearSievePair F f) :
    ∃ C : ℝ, ∀ (N : ℕ) (z D : ℝ) (q : ℕ) (X : ℝ), 0 ≤ X → 2 < z →
      (z ≤ D →
        (siftedCountDvd N z q : ℝ) ≤
          X * mainProduct z * (F (log D / log z) + C * log D ^ (-(1 / 6) : ℝ)) +
            ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
              |(shiftedPrimeSieve N z q X).rem d|) ∧
      (z ^ 2 ≤ D →
        X * mainProduct z * (f (log D / log z) - C * log D ^ (-(1 / 6) : ℝ)) -
            ∑ d ∈ (oddPrimorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
              |(shiftedPrimeSieve N z q X).rem d| ≤
          siftedCountDvd N z q) := by
  obtain ⟨L, -, hL⟩ := shiftedPrimeSieve_dimension_one
  obtain ⟨C, hC⟩ := h F f hFf L
  refine ⟨C, fun N z D q X hX hz => ?_⟩
  have := hC (shiftedPrimeSieve N z q X) z D hX hz.le
    (fun p hp => lt_of_mem_primeFactors_shiftedPrimeSieve N z q X hp) (hL N z q X)
  rwa [prod_primeFactors_shiftedPrimeSieve, siftedSum_shiftedPrimeSieve N q X hz] at this

/-! ### The size of the main term -/

/-- `|exp e - 1| ≤ |e| * exp |e|`. -/
theorem abs_exp_sub_one_le_mul_exp (e : ℝ) : |exp e - 1| ≤ |e| * exp |e| := by
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp e])]
    linarith [exp_le_one_add_mul_exp h le_rfl]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [exp_le_one_iff.mpr h])]
    have := le_mul_of_one_le_right (neg_nonneg.mpr h) (one_le_exp (neg_nonneg.mpr h))
    linarith [add_one_le_exp e]

/-- **Mertens' third theorem for the primes below `z`.** For `2 < z`, the product of
`1 - 1 / p` over the primes `p < z` differs from `exp (-γ) / log z` by at most
`C / (log z) ^ 2`. -/
theorem abs_prod_one_sub_inv_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 < z →
      |∏ p ∈ primesBetween 2 z, (1 - 1 / (p : ℝ)) - exp (-eulerMascheroniConstant) / log z| ≤
        C / log z ^ 2 := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨exp (-eulerMascheroniConstant) * (4 * |C| * exp (|C| / log 2) + 1), by positivity,
    fun z hz => ?_⟩
  -- The primes below `z` are the primes up to `n`, with `n < z ≤ n + 1`.
  have hceil : 2 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hz)
  obtain ⟨n, hn⟩ : ∃ n, ⌈z⌉₊ = n + 1 := ⟨⌈z⌉₊ - 1, by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hnz : (n : ℝ) < z := Nat.lt_ceil.mp (by omega)
  have hzn : z ≤ n + 1 := by
    have := Nat.le_ceil z
    rw [hn] at this
    exact_mod_cast this
  have hset : primesBetween 2 z = {p ∈ Ioc 0 ⌊(n : ℝ)⌋₊ | p.Prime} := by
    ext p
    rw [mem_primesBetween, mem_filter, mem_Ioc, Nat.floor_natCast]
    constructor
    · rintro ⟨hp, -, hpz⟩
      have := Nat.lt_ceil.mpr hpz
      exact ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨-, hpn⟩, hp⟩
      exact ⟨hp, by exact_mod_cast hp.two_le, lt_of_le_of_lt (by exact_mod_cast hpn) hnz⟩
  rw [hset, Mertens.prod_one_minus_div_prime_eq (by linarith)]
  have hE := hC n hn2
  set a := log (n : ℝ) with ha_def
  set b := log z with hb_def
  set e := Mertens.E₃ n with he_def
  set g := exp (-eulerMascheroniConstant) with hg_def
  have ha2 : log 2 ≤ a := log_le_log two_pos hn2
  have ha : 0 < a := hlog2.trans_le ha2
  have hab : a ≤ b := log_le_log (by linarith) hnz.le
  have hba : b ≤ a + 1 / 2 := by
    have h1 : b ≤ log ((n : ℝ) * (3 / 2)) := log_le_log (by linarith) (by linarith)
    rw [log_mul (by linarith) (by norm_num)] at h1
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hhalf : 1 / 2 ≤ a := by
    have := log_two_gt_d9
    linarith
  have hb : 0 < b := ha.trans_le hab
  have hia : a⁻¹ ≤ 2 * b⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb]
    linarith
  have hia0 : 0 < a⁻¹ := inv_pos.mpr ha
  have hib0 : 0 < b⁻¹ := inv_pos.mpr hb
  have he : |e| ≤ |C| * a⁻¹ := hE.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hia0.le)
  have he0 : |e| ≤ |C| / log 2 := he.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog2 ha2) (abs_nonneg C))
  have hexp : |exp e - 1| ≤ |C| * (2 * b⁻¹) * exp (|C| / log 2) :=
    (abs_exp_sub_one_le_mul_exp e).trans
      (mul_le_mul (he.trans (mul_le_mul_of_nonneg_left hia (abs_nonneg C)))
        (exp_le_exp.mpr he0) (exp_pos _).le (by positivity))
  have hg : 0 < g := exp_pos _
  have hsplit : g * exp e / a - g / b =
      g * ((exp e - 1) * a⁻¹) + g * ((b - a) * a⁻¹ * b⁻¹) := by
    field_simp
    ring
  have hdiff : 0 ≤ (b - a) * a⁻¹ * b⁻¹ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hia0.le) hib0.le
  rw [hsplit]
  calc |g * ((exp e - 1) * a⁻¹) + g * ((b - a) * a⁻¹ * b⁻¹)|
      ≤ g * (|exp e - 1| * a⁻¹) + g * ((b - a) * a⁻¹ * b⁻¹) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul g ((exp e - 1) * a⁻¹), abs_mul g ((b - a) * a⁻¹ * b⁻¹),
          abs_mul (exp e - 1), abs_of_pos hg, abs_of_pos hia0, abs_of_nonneg hdiff]
    _ ≤ g * (|C| * (2 * b⁻¹) * exp (|C| / log 2) * (2 * b⁻¹)) +
          g * (1 / 2 * (2 * b⁻¹) * b⁻¹) := by
        have h1 : |exp e - 1| * a⁻¹ ≤ |C| * (2 * b⁻¹) * exp (|C| / log 2) * (2 * b⁻¹) :=
          mul_le_mul hexp hia hia0.le (by positivity)
        have h2 : (b - a) * a⁻¹ * b⁻¹ ≤ 1 / 2 * (2 * b⁻¹) * b⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hia hia0.le (by norm_num)) hib0.le
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hg.le)
          (mul_le_mul_of_nonneg_left h2 hg.le)
    _ = g * (4 * |C| * exp (|C| / log 2) + 1) / b ^ 2 := by
        field_simp
        ring

/-- **The main term in terms of the twin prime constant.** For `2 < z`, `mainProduct z` differs
from `2 * exp (-γ) * twinProduct z / log z` by at most `C / (log z) ^ 2`. Here `twinProduct z`
is the partial product of the twin prime constant, and `1 / 2 < twinProduct z ≤ 1`. -/
theorem abs_mainProduct_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 < z →
      |mainProduct z - 2 * exp (-eulerMascheroniConstant) * twinProduct z / log z| ≤
        C / log z ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := abs_prod_one_sub_inv_sub_le
  refine ⟨2 * C, by positivity, fun z hz => ?_⟩
  have hT := twinProduct_pos z
  have heq : mainProduct z - 2 * exp (-eulerMascheroniConstant) * twinProduct z / log z =
      2 * twinProduct z * (∏ p ∈ primesBetween 2 z, (1 - 1 / (p : ℝ)) -
        exp (-eulerMascheroniConstant) / log z) := by
    rw [mainProduct_eq_two_mul hz]
    ring
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  calc 2 * twinProduct z * |∏ p ∈ primesBetween 2 z, (1 - 1 / (p : ℝ)) -
        exp (-eulerMascheroniConstant) / log z|
      ≤ 2 * 1 * (C / log z ^ 2) :=
        mul_le_mul (by linarith [twinProduct_le_one z]) (hC z hz) (abs_nonneg _) (by norm_num)
    _ = 2 * C / log z ^ 2 := by ring

/-- A lower bound for the main term: for `2 < z`,
`exp (-γ) / log z - C / (log z) ^ 2 ≤ mainProduct z`. -/
theorem mainProduct_ge :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 < z →
      exp (-eulerMascheroniConstant) / log z - C / log z ^ 2 ≤ mainProduct z := by
  obtain ⟨C, hC0, hC⟩ := abs_mainProduct_sub_le
  refine ⟨C, hC0, fun z hz => ?_⟩
  have hlz : 0 < log z := log_pos (by linarith)
  have h := (abs_le.mp (hC z hz)).1
  have hT : exp (-eulerMascheroniConstant) / log z ≤
      2 * exp (-eulerMascheroniConstant) * twinProduct z / log z := by
    rw [div_le_div_iff_of_pos_right hlz]
    nlinarith [half_lt_twinProduct z, exp_pos (-eulerMascheroniConstant)]
  linarith

end LeanSieve.Chen
