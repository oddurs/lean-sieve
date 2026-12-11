/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The entire exponential integral and the Euler–Mascheroni constant: statement

The statement uses definitions from Mathlib only. `γ` is `Real.eulerMascheroniConstant`.

The statement was written for the plan of this project. No text was compared with it. The
function `Ein z`, the integral of `(1 - exp (-u)) / u` over `[0, z]`, is the exponent of the
adjoint function of the linear sieve.
-/

@[expose] public noncomputable section

namespace Challenge

/-- The integral of `(1 - exp (-u)) / u` over `[0, z]`, minus `log z`, tends to `γ` as
`z → ∞`.

The integrand has the value 0 at `u = 0` in Lean, and the value at one point does not change
the integral. An integral of a function that is not integrable is 0 in Lean. The difference
would then be `-log z`, which has no finite limit. So the statement is false, not empty, if
the integrand is not integrable. -/
def ExpIntegralLimit : Prop :=
  Filter.Tendsto (fun z : ℝ => (∫ u in (0 : ℝ)..z, (1 - Real.exp (-u)) / u) - Real.log z)
    Filter.atTop (nhds Real.eulerMascheroniConstant)

end Challenge
