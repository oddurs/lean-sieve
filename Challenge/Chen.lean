/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card

/-!
# Chen's theorem: statements

Chen's theorem in its two classical forms, and the lower bound for the count that the proof
gives. The statements use definitions from Mathlib only.

Reference: J. R. Chen, *On the representation of a larger even integer as the sum of a prime
and the product of at most two primes*, Sci. Sinica 16 (1973), 157–176.
-/

@[expose] public noncomputable section

namespace Challenge

/-- `n` is a prime or a product of two primes. The two primes can be equal. -/
def IsP2 (n : ℕ) : Prop := n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- Chen's theorem for the shift 2: infinitely many primes `p` have `p + 2` equal to a prime
or a product of two primes. -/
def ChenTwinTheorem : Prop := {p : ℕ | p.Prime ∧ IsP2 (p + 2)}.Infinite

/-- The lower bound that the proof of Chen's theorem gives: the primes `p ≤ N` with `p + 2`
equal to a prime or a product of two primes number at least `c N / (log N) ^ 2`. -/
def ChenTwinCountBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N / Real.log N ^ 2 ≤ ({p : ℕ | p ≤ N ∧ p.Prime ∧ IsP2 (p + 2)}.ncard : ℝ)

/-- Chen's theorem: each large even number is the sum of a prime and a number that is a
prime or a product of two primes. -/
def ChenGoldbachTheorem : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p m : ℕ, p.Prime ∧ IsP2 m ∧ p + m = N

end Challenge
