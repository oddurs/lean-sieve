# Statement review

The kernel checks a proof against a statement. Nothing checks the statement against the
mathematics. A wrong statement in `Challenge/` passes the build, the audit and the second
kernel check. This review is the only check on a statement.

## When

Review each new statement and each changed statement in `Challenge/` before the merge.
Review each new definition that a statement uses.

## Who

The reviewer did not write the statement. The reviewer can be a person or an automated
reviewer. The author does not review their own statement.

## Procedure

Do the steps in this order for each statement.

1. **Restate.** Read the Lean term only. Do not read the docstring. Write the statement in
   plain mathematics, with every quantifier and every bound. Then read the docstring and
   compare. A difference is a finding.
2. **Attack.** Try to prove the negation. Compute small cases and look for a
   counterexample. Use the smallest values that the hypotheses allow: 0, 1, 2 and the
   first value above each threshold.
3. **Check each hypothesis for vacuity.** Give one object that satisfies all hypotheses
   together. If no object exists, the statement is true and empty.
4. **Check each conclusion for triviality.** Ask whether a trivial bound implies the
   conclusion: the size of the ambient set, a bound with no saving, a constant that the
   statement lets the prover choose after the variable. Check the order of the quantifiers.
5. **Check the edge cases of the Lean definitions.** Each of these returns a value where
   the mathematics has none or has another value:
   - Subtraction in `ℕ` stops at 0: `2 - 3 = 0`.
   - Division by zero gives 0, in `ℕ` and in `ℝ`. Division in `ℕ` rounds down.
   - `Real.log x = Real.log |x|` for `x < 0`, and `Real.log 0 = 0`.
   - `Real.sqrt` of a negative number is 0. `x ^ y` for real `y` and `x < 0` is not the
     real power.
   - `Set.ncard` of an infinite set is 0. So is `Nat.card` of an infinite type.
   - `⌊x⌋₊` is 0 for `x < 0`.
   - `Finset.range n` stops at `n - 1`. `Finset.Icc a b` includes both ends.
   - A cast changes the operation: `((a - b : ℕ) : ℝ)` is not `(a : ℝ) - b`.
   - A sum over a set that is not summable is 0. A limit that does not exist has a junk
     value. An integral of a function that is not integrable is 0.

   For each such term in the statement, find the inputs that reach the junk value. Decide
   whether the statement is still the intended one for those inputs.
6. **Compare with a source.** Open the cited source and read the theorem there. Compare
   the hypotheses, the constants, the ranges and the direction of each inequality. If you
   did not read a source, say so. Do not cite from memory.
7. **Check the definition tests.** Each new definition needs a check in `Audit.lean` that
   fails under the most likely misstatement. See [conventions.md](conventions.md).

## Record

Write the result in the pull request under the heading "Statement review". Use one short
list for each statement:

- the restatement in plain mathematics
- each attempt: what you tried and what the attempt showed
- each step that you did not do, and why
- the verdict: no defect found, or the defect with the inputs that show the defect

"No defect found" is not "correct". Say what the review did not cover.

## When the review finds a defect

Do not fix the statement in the same pull request as a proof. Report the defect with a
counterexample or with the exact difference from the source. A change to a statement is
its own pull request. The description says what the old statement means and what the new
statement means.
