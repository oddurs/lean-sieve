/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Twin primes: statements

Brun's theorem and the sieve upper bound for the number of twin primes.
The statements use definitions from Mathlib only.
-/

@[expose] public noncomputable section

namespace Challenge

/-- `p` is the smaller member of a twin prime pair. -/
def IsTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

instance : DecidablePred IsTwinPrime := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The number of twin primes `p ≤ N`. -/
def twinPrimeCount (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter IsTwinPrime).card

/-- The sieve upper bound: the number of twin primes up to `N` is `O(N / (log N) ^ 2)`. -/
def TwinPrimeCountBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → (twinPrimeCount N : ℝ) ≤ C * N / Real.log N ^ 2

/-- Brun's theorem: the sum of the reciprocals of the twin primes converges. -/
def BrunTheorem : Prop :=
  Summable fun p : ℕ => if IsTwinPrime p then (1 : ℝ) / p else 0

end Challenge
