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

-- Each definition has one check that fails under the most likely misstatement.
example : Challenge.IsTwinPrime 3 := by decide
example : ¬ Challenge.IsTwinPrime 7 := by decide
example : Challenge.twinPrimeCount 20 = 4 := by decide
