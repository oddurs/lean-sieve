/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The level of distribution of the primes `p` with `d ∣ p + 2`: statement

The statement uses definitions from Mathlib only. `π N` is `Nat.primeCounting N`, the number
of primes `p ≤ N`. `φ` is `Nat.totient`.

The statement is the Bombieri–Vinogradov theorem for the one class `-2` modulo `d`, with
`π N / φ d` as the expected count. The usual form has the logarithmic integral in place of
`π N` and the maximum over all classes. This project did not compare the statement with a
text. The proof takes the Bombieri–Vinogradov theorem for `ψ` from the formal-papers project.

The remainder of the sieve of `Challenge.ShiftedPrimeSieveExists` with `q = 1` and `X = π N`
at an odd `d` is the term of this sum, less 1 when `d = 1` and `2 ≤ N`.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The primes `p ≤ N` with `d ∣ p + 2` have the level of distribution `1 / 2`.

For each `A > 0`, numbers `B > 0` and `C > 0` exist with this property. Let `N ≥ 3` and
`Q ≤ √N / (log N) ^ B`. Then the sum over the odd `d` with `1 ≤ d ≤ Q` of
`|#{p ≤ N : p prime, d ∣ p + 2} - π N / φ d|` is at most `C N / (log N) ^ A`. -/
def ShiftedPrimeRemainderSum : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Q : ℝ), 3 ≤ N →
    Q ≤ Real.sqrt N / Real.log N ^ B →
    ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Odd,
        |({p : ℕ | p ≤ N ∧ p.Prime ∧ d ∣ p + 2}.ncard : ℝ) -
          (Nat.primeCounting N : ℝ) / (Nat.totient d : ℝ)| ≤
      C * N / Real.log N ^ A

end Challenge
