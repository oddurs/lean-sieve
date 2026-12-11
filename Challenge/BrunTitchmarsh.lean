/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Brun–Titchmarsh: statements

The statements in this file use definitions from Mathlib only, so a reader can check their
meaning without reading any proof.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The number of primes `p` with `x ≤ p ≤ x + y`. -/
def primesInInterval (x y : ℝ) : ℕ :=
  ((Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊).filter Nat.Prime).card

/-- A Selberg sieve bound for primes in a short interval, with a free sieve level `z`.
The main term is `2 * y / log z`. The second term bounds the sieve remainder. -/
def BrunTitchmarshWithLevel : Prop :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 1 < z →
    (primesInInterval x y : ℝ) ≤ 2 * y / Real.log z + 6 * z * (1 + Real.log z) ^ 3

end Challenge
