# Files from formal-papers

These files are copies from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit
`7308d778fb017668cbed66cd6ebb2cd693f6d181`. The files have no changes. The licence is
Apache-2.0, in [LICENSE](LICENSE). The authors are the Formal Papers Authors.

## The fundamental lemma

| File | Content |
|---|---|
| `PaperLib/NumberTheory/Sieve/Defs.lean` | `BoundingSieve.IsLowerMoebius`, `Finset.siftedSum` |
| `PaperLib/NumberTheory/Sieve/DualDensity.lean` | The dual density of a sieve |
| `PaperLib/NumberTheory/Sieve/BetaSieve.lean` | The beta sieve weights and the Buchstab identity |
| `PaperLib/NumberTheory/Sieve/BetaSieveLemma.lean` | `Nat.IsOneSidedSieveDimension`, the beta sieve bounds |
| `PaperLib/NumberTheory/Sieve/FundamentalLemma.lean` | The fundamental lemma of sieve theory |

These five files import each other and Mathlib only.

## The Bombieri–Vinogradov theorem

`PaperLib/NumberTheory/Sieve/FullBombieriVinogradov.lean` proves
`Chebyshev.exists_bombieri_vinogradov_psiIntMod`. The 19 files of this table are that file
and each file of formal-papers that it imports. The content column is the title of the
module docstring of the file. These files also import the 70 files of
[vendor/TauCeti](../TauCeti/README.md).

| File | Content |
|---|---|
| `PaperLib/Dynamics/NilfactorGowers/LandauLogDeriv.lean` | Landau's Local Log-Derivative Bound and Elementary Zeta/L-Function Bounds |
| `PaperLib/Dynamics/NilfactorGowers/PerronContour.lean` | Truncated Perron Error Bounds and Rectangle Contour Shifts |
| `PaperLib/Dynamics/NilfactorGowers/SiegelTheorem.lean` | Siegel's Theorem and Uniform Zero-Free Regions for Dirichlet `L`-Functions |
| `PaperLib/Dynamics/NilfactorGowers/SiegelWalfisz.lean` | The Prime Number Theorem and Siegel–Walfisz Theorem |
| `PaperLib/Dynamics/NilfactorGowers/ZeroFreeRegion.lean` | Classical Zero-Free Regions and Vertical-Strip Log-Derivative Bounds |
| `PaperLib/NumberTheory/Analytic/PolyaVinogradov.lean` | Twisted Chebyshev Sums and the Pólya–Vinogradov Inequality |
| `PaperLib/NumberTheory/Analytic/VaughanIdentity.lean` | Vaughan's Convolution Identity and Mean-Square Arithmetic Bounds |
| `PaperLib/NumberTheory/Analytic/FareyArcs/Basic.lean` | Farey Major/Minor Arc Dissection and Linear Exponential Sum Bounds |
| `PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean` | Nearest-Integer Distance, Standard Additive Character, and Trigonometric Polynomials |
| `PaperLib/NumberTheory/Analytic/FareyArcs/ReciprocalSum.lean` | Reciprocal Rational-Approximation Sums |
| `PaperLib/NumberTheory/Analytic/LargeSieve/Arithmetic.lean` | Montgomery's Arithmetic Large Sieve and the Explicit Brun–Titchmarsh Bound |
| `PaperLib/NumberTheory/Analytic/LargeSieve/Basic.lean` | Well-Spaced Frequencies, Sifted Sets, and Gallagher's Sobolev–Fourier Inequality |
| `PaperLib/NumberTheory/Analytic/LargeSieve/Inequality.lean` | Additive, Rational, Multiplicative, and Bilinear Large Sieve Inequalities |
| `PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean` | Bilinear and Hyperbolic Multiplicative Large Sieve Inequalities |
| `PaperLib/NumberTheory/Sieve/BombieriVinogradov.lean` | Unconditional Prime-Modulus Bombieri–Vinogradov Equidistribution |
| `PaperLib/NumberTheory/Sieve/FullBombieriVinogradov.lean` | Full-Moduli Bombieri–Vinogradov Equidistribution and Admissible Primes |
| `PaperLib/NumberTheory/Sieve/TypeIIPerron.lean` | Vaughan Type I/II Character-Sum Bounds via Truncated Perron Integrals |
| `PaperLib/NumberTheory/Sieve/VaughanCharacterSum.lean` | Vaughan's Character-Sum Decomposition and Prime-Modulus Type I Bounds |
| `PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean` | Chebyshev--Mertens Prime Sums, Divisor Moments, and Divisor--Totient Second Moments |

## Why a copy

A Lake dependency on the source project clones that project and its three other
dependencies in each CI run. The four clones took 152 seconds and 6.2 GB on 2026-12-11. The
project needs 24 of the files of formal-papers and 70 of the files of TauCeti. The copies of
those 94 files have 37 000 lines.

## Rules

- Do not edit a file in this directory. Make a change in the source project, or copy the
  declaration into `LeanSieve/` and change the copy.
- To update, copy each file of this directory from one newer commit, change the commit in
  this file, and run `scripts/task check`. A newer file can import a file that is not here.
  Copy that file also, from the same commit. Update `vendor/TauCeti` to the commit of
  TauCeti that the newer formal-papers commit requires.
- A statement that this project uses from these files must be read here. The source
  project says that its statements can differ from the mathematics that they name.
