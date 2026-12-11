/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.LinearSieveFunctions
public import LeanSieve.LinearSieve.Monotone

/-!
# The linear sieve functions: proofs of the statements

This file proves `Challenge.LinearSieveFunctions` and `Challenge.LinearSieveMonotone`. Each
proof collects theorems of `Functions.lean` and `Monotone.lean`. The arguments are the method
of steps and the inner product method, as those files describe them.
-/

public section

namespace LeanSieve

open Challenge LinearSieve

/-- The linear sieve functions exist, the conditions determine them, and `f` has a closed
form on `[2, 4]`. -/
theorem linearSieveFunctions : LinearSieveFunctions :=
  ⟨exists_pair,
    fun _ _ _ _ h₁ h₂ _ hs =>
      pair_unique h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2
        h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2 hs,
    fun _ _ h _ hs2 hs4 => f_eq h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2 hs2 hs4⟩

/-- The linear sieve functions are monotone, and `0 ≤ f < F`. -/
theorem linearSieveMonotone : LinearSieveMonotone := fun _ _ h =>
  ⟨fun _ hs => adjoint_identity h hs, fun _ hs => ⟨f_nonneg_of_pos h hs, f_lt_F h hs⟩,
    F_antitoneOn_Ioi h, f_monotoneOn_Ioi h⟩

end LeanSieve
