# Files from TauCeti

These files are copies from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at commit
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, the tag `v4.36.0`. The files have no changes. The
licence is Apache-2.0, in [LICENSE](LICENSE). The authors are the Tau Ceti contributors.

formal-papers at the commit of [vendor/formal-papers](../formal-papers/README.md) requires
TauCeti at this tag. The 70 files of this directory are each file of TauCeti that the proof
of the Bombieri–Vinogradov theorem in `vendor/formal-papers` imports. The content column is
the title of the module docstring of the file.

| File | Content |
|---|---|
| `TauCeti/Algebra/BigOperators/Intervals.lean` | Sums over intervals of natural numbers and integers |
| `TauCeti/Analysis/PSeries.lean` | `p`-series and weighted summability from sublevel counts |
| `TauCeti/Analysis/Asymptotics/Lemmas.lean` | Elementary asymptotic criteria |
| `TauCeti/Analysis/Calculus/RealCharts.lean` | Elementary real charts for one-dimensional changes of variables |
| `TauCeti/Analysis/Complex/BranchLogRoot.lean` | Holomorphic branches of `log` and of `n`-th roots on a simply connected domain |
| `TauCeti/Analysis/Complex/Coordinates.lean` | Real coordinates of the complex plane |
| `TauCeti/Analysis/Fourier/ZMod.lean` | The discrete Fourier transform on `ZMod N`: reductions and integrality |
| `TauCeti/Analysis/MellinTransform/Basic.lean` | Basic identities for Mellin transforms |
| `TauCeti/Analysis/MellinTransform/UpperTail.lean` | Upper Mellin tails |
| `TauCeti/Analysis/Meromorphic/Divisor.lean` | Divisors and orders of meromorphic functions |
| `TauCeti/Analysis/Meromorphic/Order.lean` | Meromorphic order from limits, bounds and connected sets |
| `TauCeti/Analysis/Real/Sqrt.lean` | Rescaling by a square root |
| `TauCeti/Analysis/SpecialFunctions/ImproperIntegrals.lean` | Improper-integral asymptotics and logarithmic decay |
| `TauCeti/Analysis/SpecialFunctions/LogIntegral.lean` | The logarithmic integral |
| `TauCeti/Analysis/SpecialFunctions/Sqrt.lean` | Square-root displacement estimates and limits at zero |
| `TauCeti/Analysis/SpecialFunctions/Beta/Basic.lean` | Euler's beta integrals, in real-valued form |
| `TauCeti/Analysis/SpecialFunctions/Gamma/Basic.lean` | Measurability, reciprocal bounds, and ratio asymptotics of the Gamma function |
| `TauCeti/Analysis/SpecialFunctions/Integrals/MellinWeight.lean` | The Mellin weight `η t^(-1-η)` on `(1, ∞)` |
| `TauCeti/Analysis/SpecialFunctions/Log/Base.lean` | Comparisons of powers and logarithms |
| `TauCeti/Analysis/SpecialFunctions/Log/Bounds.lean` | Elementary bounds for the real logarithm |
| `TauCeti/Analysis/SpecialFunctions/Log/Deriv.lean` | Differentiation involving the logarithm |
| `TauCeti/Analysis/SpecialFunctions/Log/Factorial.lean` | Two-sided bounds on `log ⌊x⌋!` with half-logarithmic error |
| `TauCeti/Analysis/SpecialFunctions/Pow/Real.lean` | Real powers |
| `TauCeti/Analysis/SpecialFunctions/Trigonometric/Arctan.lean` | Complementary arctangents at the corners of a rectangle, and bounds on `arctan` |
| `TauCeti/Analysis/SpecialFunctions/Trigonometric/NonnegCombination.lean` | Nonnegative trigonometric combinations |
| `TauCeti/Analysis/SpecificLimits/ReciprocalSeries.lean` | Reciprocal series of consecutive integers |
| `TauCeti/Data/Nat/GCD.lean` | Coprimality and nonzero least common multiples |
| `TauCeti/Data/ZMod/Count.lean` | Counting residues by a condition on their reduction |
| `TauCeti/Data/ZMod/FinEquiv.lean` | Applying `ZMod.finEquiv` |
| `TauCeti/Data/ZMod/Units.lean` | Units and coprimality over `ZMod d` |
| `TauCeti/LinearAlgebra/Complex/Determinant.lean` | Real determinants of complex and real-linear maps |
| `TauCeti/LinearAlgebra/Complex/Module.lean` | Real-linear evaluation and scalar multiplication on the complex plane |
| `TauCeti/MeasureTheory/Function/LocallyIntegrable.lean` | Local integrability |
| `TauCeti/MeasureTheory/Integral/RpowLaplace.lean` | Negative powers as Gamma mixtures of exponentials |
| `TauCeti/NumberTheory/AbelSummation.lean` | Consequences of Abel summation for partial sums |
| `TauCeti/NumberTheory/PrimeCounting.lean` | Partial products over primes along cofinal cutoffs |
| `TauCeti/NumberTheory/SumPrimePow.lean` | Finite sums over prime powers |
| `TauCeti/NumberTheory/ArithmeticDirichletSeries/Perron/Basic.lean` | The truncated Perron kernel |
| `TauCeti/NumberTheory/ArithmeticDirichletSeries/Perron/Formula.lean` | The arithmetic Perron formula |
| `TauCeti/NumberTheory/ArithmeticFunction/VonMangoldt.lean` | The von Mangoldt function at the higher prime powers |
| `TauCeti/NumberTheory/Chebyshev/LogFactorial.lean` | Chebyshev's identity for `log ⌊x⌋!` |
| `TauCeti/NumberTheory/Chebyshev/Mertens.lean` | Mertens' first and second theorems for rational primes |
| `TauCeti/NumberTheory/Chebyshev/PrimeTail.lean` | The reciprocal-square logarithmic prime tail |
| `TauCeti/NumberTheory/DirichletCharacter/ArithmeticFunction.lean` | Arithmetic functions of products of Dirichlet characters |
| `TauCeti/NumberTheory/DirichletCharacter/Basic.lean` | Basic facts about Dirichlet characters |
| `TauCeti/NumberTheory/DirichletCharacter/Conductor.lean` | Dirichlet character conductors |
| `TauCeti/NumberTheory/DirichletCharacter/GaussSum.lean` | Primitive Dirichlet Gauss sums in characteristic zero |
| `TauCeti/NumberTheory/DirichletCharacter/PartialSum.lean` | Partial sums of nonprincipal Dirichlet characters |
| `TauCeti/NumberTheory/DirichletCharacter/Quadratic.lean` | Quadratic Dirichlet characters under level changes and products, and at a prime level |
| `TauCeti/NumberTheory/DirichletCharacter/LFunction/Bounds.lean` | A level-dependent bound for continued Dirichlet L-functions |
| `TauCeti/NumberTheory/DirichletCharacter/LFunction/ChangeLevel.lean` | Uniform bounds for deleted Euler factors |
| `TauCeti/NumberTheory/DirichletCharacter/LFunction/Conjugate.lean` | Reflection of continued Dirichlet L-functions |
| `TauCeti/NumberTheory/DirichletCharacter/LFunction/LogDeriv.lean` | Uniform Euler logarithmic derivatives of Dirichlet `L`-functions |
| `TauCeti/NumberTheory/LSeries/Conjugate.lean` | Conjugating Dirichlet series |
| `TauCeti/NumberTheory/LSeries/Convergence.lean` | Ordinary convergence of a Dirichlet series, and its abscissa |
| `TauCeti/NumberTheory/LSeries/RiemannZeta.lean` | The Riemann zeta function at real arguments |
| `TauCeti/NumberTheory/LSeries/SumCoeff.lean` | Analytic continuation of an L-series from a bound on its partial sums |
| `TauCeti/NumberTheory/LSeries/ThreeFourOne.lean` | The 3-4-1 positivity combination |
| `TauCeti/NumberTheory/LSeries/ZetaMul.lean` | The `L`-series of `ζ * χ` |
| `TauCeti/NumberTheory/LSeries/Quadratic/Character.lean` | Positivity of the `L`-function of a quadratic character on `[1, ∞)` |
| `TauCeti/NumberTheory/LSeries/Quadratic/Pair/Basic.lean` | Four-factor coefficients for a pair of Dirichlet characters |
| `TauCeti/NumberTheory/LSeries/Quadratic/Pair/Bounds.lean` | Uniform bounds for the two-character L-function product |
| `TauCeti/NumberTheory/LSeries/RiemannZeta/LogDerivNearOne.lean` | The logarithmic derivative of the Riemann zeta function near `s = 1` |
| `TauCeti/NumberTheory/LegendreSymbol/AddCharacter.lean` | Primitive additive characters |
| `TauCeti/NumberTheory/MulChar/Basic.lean` | Basic facts about multiplicative characters |
| `TauCeti/NumberTheory/PrimeFactors/Bounds.lean` | Bounds for products and logarithmic sums over prime divisors |
| `TauCeti/Order/Filter/AtTopBot.lean` | Diagonal indices and floor cutoffs along `atTop` |
| `TauCeti/Order/SuccPred/IntermediateValue.lean` | Discrete intermediate values |
| `TauCeti/Topology/Algebra/Support.lean` | Topological support of a translate |
| `TauCeti/Topology/Order/OrderClosed.lean` | Bounds in ordered topological spaces |

## Why a copy

See [vendor/formal-papers/README.md](../formal-papers/README.md). TauCeti has 33 900 Lean files,
and its clone has 1.7 GB.

## Options

`lakefile.toml` builds these files with `autoImplicit = true` and
`relaxedAutoImplicit = true`. These are the default values of Lean, and the source project
builds with them. `TauCeti/NumberTheory/ArithmeticDirichletSeries/Perron/Formula.lean` does
not build with `autoImplicit = false`, the option of this project.

## Rules

- Do not edit a file in this directory. Make a change in the source project, or copy the
  declaration into `LeanSieve/` and change the copy.
- To update, follow the rule in
  [vendor/formal-papers/README.md](../formal-papers/README.md). Use the commit of TauCeti
  that formal-papers requires, and change the commit in this file.
- A statement that this project uses from these files must be read here.
