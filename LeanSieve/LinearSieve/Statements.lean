/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.ExpIntegral
public import Challenge.LinearSieveFunctions
public import Challenge.LinearSieveIterates
public import Challenge.PartialSummation
public import LeanSieve.LinearSieve.ExpIntegral
public import LeanSieve.LinearSieve.Iterates
public import LeanSieve.LinearSieve.Monotone
public import LeanSieve.LinearSieve.PartialSummation

/-!
# The linear sieve functions: proofs of the statements

This file proves `Challenge.LinearSieveFunctions` and `Challenge.LinearSieveMonotone`. Each
proof collects theorems of `Functions.lean` and `Monotone.lean`. The arguments are the method
of steps and the inner product method, as those files describe them.

The file also proves `Challenge.ExpIntegralLimit`, `Challenge.SievePartialSummation`,
`Challenge.LinearSieveWeight` and `Challenge.LinearSieveIterates`. The proofs are in
`ExpIntegral.lean`, `PartialSummation.lean`, `Weight.lean` and `Iterates.lean`. The statement
file defines the weight and the iterates a second time, so that a reader of the statements
needs no proof file. The first part of this file proves that the two definitions are equal.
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

/-! ### The definitions of the statements are the definitions of the proofs -/

namespace LinearSieve

theorem sieveWeight_eq : sieveWeight = weight := rfl

theorem sieveWeightConst_eq : sieveWeightConst = weightConst := rfl

theorem sieveIterate_eq (n : ℕ) : sieveIterate n = sieveIter n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih =>
    funext s
    rw [sieveIterate, sieveIter_add_two, ih, iterCut]

/-- The left end of the domain of `f_n`, in the form of the statement. -/
theorem ite_even_eq_iterDom (n : ℕ) : (if Even n then (2 : ℝ) else 1) = iterDom n := rfl

end LinearSieve

/-! ### The proofs of the statements of the weight, the iterates and the two lemmas -/

/-- The entire exponential integral minus the logarithm tends to `γ`. -/
theorem expIntegralLimit : ExpIntegralLimit :=
  tendsto_integral_one_sub_exp_neg_div_sub_log

/-- Partial summation for a sieve of dimension 1, in the two forms. -/
theorem sievePartialSummation : SievePartialSummation := fun _ _ _ _ _ ha haz hS hg hV =>
  ⟨fun _ hφ hφ0 => sum_mul_prod_mul_le_log ha haz hS hg hφ hφ0 hV,
    fun _ _ hD hΦ hΦc hΦ0 => sum_mul_prod_mul_comp_le ha haz hD hS hg hΦ hΦc hΦ0 hV⟩

/-- The bounds on the weight `h` and the value of `α`. -/
theorem linearSieveWeight : LinearSieveWeight := by
  rw [LinearSieveWeight, sieveWeight_eq, sieveWeightConst_eq]
  exact ⟨fun _ hs => weightTail_le hs, fun _ h1 h3 => weightTail_three_le h1 h3,
    weightConst_gt, weightConst_lt, fun _ hs => weight_sub_one_le hs⟩

/-- The functions `f_n` are continuous, nonnegative and antitone, and the weight bounds them. -/
theorem linearSieveIterates : LinearSieveIterates := fun n hn => by
  rw [sieveIterate_eq, sieveWeight_eq, sieveWeightConst_eq, ite_even_eq_iterDom]
  exact ⟨continuousOn_sieveIter hn, fun _ hs => sieveIter_nonneg hn hs, antitoneOn_sieveIter hn,
    integrableOn_sieveIter_sub_one hn le_rfl, fun _ hs => sieveIter_le hn hs⟩

end LeanSieve
