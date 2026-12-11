/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.FundamentalLemma
public import PaperLib.NumberTheory.Sieve.BetaSieveLemma

/-!
# The fundamental lemma of sieve theory

The proof is the beta sieve of Rosser and Iwaniec with `β = 9 κ + 1`, after Friedlander and
Iwaniec, *Opera de Cribro*, Chapter 6. The formal-papers project formalised that argument.
This file restates its two bounds, `BoundingSieve.siftedSum_le_betaSieve_upper` and
`BoundingSieve.betaSieve_lower_le_siftedSum`, with definitions from Mathlib only.
-/

public section

namespace LeanSieve

open Challenge

/-- The fundamental lemma of sieve theory with the error factor `exp (9 κ - s) K ^ 10`. -/
theorem fundamentalLemma : FundamentalLemma := by
  intro S κ K z D hX hκ hK hz hD hpz hdim hs
  have hdim' : Nat.IsOneSidedSieveDimension S.prodPrimes S.nu κ K :=
    ⟨hκ, hK, ⟨S.nu_mult.1, fun _ _ _ _ hab => S.nu_mult.2 hab⟩,
      fun p hp => ⟨(S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)).le,
        S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)⟩,
      fun w y hw hwy => hdim w y hw hwy⟩
  have hlogz : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hzD : z ^ (Real.log D / Real.log z) = D := by
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogz, Real.exp_log hD]
  have hup := S.siftedSum_le_betaSieve_upper hX hdim' hz hpz hs hzD
  have hlow := S.betaSieve_lower_le_siftedSum hX hdim' hz hpz hs hzD
  constructor <;> linarith

end LeanSieve
