/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import Challenge.BrunTitchmarsh
public import PrimeNumberTheoremAnd.BrunTitchmarsh

/-!
# Brun–Titchmarsh: proofs

The proof is Arend Mellendijk's Selberg sieve argument from the PrimeNumberTheoremAnd project.
This file restates his result against the statement in `Challenge.BrunTitchmarsh`.
-/

public section

namespace LeanSieve

theorem brunTitchmarshWithLevel : Challenge.BrunTitchmarshWithLevel :=
  fun x y z hx hy hz => BrunTitchmarsh.primesBetween_le x y z hx hy hz

end LeanSieve
