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
