# Prior art

A record of what other Lean projects prove in sieve theory. Read this file before you
choose a target. Each row gives the commit that was read and says how far the check went.

Last survey: 2026-12-11. `scripts/prior-art` found goldbach-lean after the first survey
missed it. Run that script before you choose a target.

## How far a check went

- **Built**: the files and their imports were copied into a scratch project on Lean
  v4.36.0 and Mathlib v4.36.0. The build passed, and `#print axioms` showed `propext`,
  `Classical.choice` and `Quot.sound` only. The statement was read.
- **Read**: the statement and the module docstring were read. Nothing was built.
- **Listed**: the README or the file names were read. Nothing else.

## Results

| Result | Where | Check |
|---|---|---|
| Fundamental lemma of sieve theory on `BoundingSieve`, error `C u ^ (-u / 2)` | formal-papers, `BoundingSieve.exists_abs_siftedSum_sub_le_rpow` | Built |
| Beta sieve upper and lower bounds, error `exp (9 κ - s) K ^ 10` | formal-papers, `BoundingSieve.siftedSum_le_betaSieve_upper`, `BoundingSieve.betaSieve_lower_le_siftedSum` | Built |
| Bombieri–Vinogradov for all moduli `q ≤ √x / (log x) ^ B`, with the maximum over `y ≤ x` | formal-papers, `Chebyshev.exists_bombieri_vinogradov_psiIntMod` | Built |
| Siegel–Walfisz, Siegel's theorem, a zero-free region, Vaughan's identity, the large sieve | formal-papers and TauCeti, in the imports of the row above | Built, statements not read |
| Brun–Titchmarsh in progressions, constant 2, no error term | atlas-lean, `brun_titchmarsh` | Read |
| Brun–Titchmarsh with constant `2 + ε` | formal-papers, `Nat.primeCountingMod_le_two_add_eps_mul` | Read |
| Weighted and arithmetic large sieve (Montgomery–Vaughan) | atlas-lean, `weightedLargeSieve`, `arithmeticLargeSieve_progression` | Read |
| Optimal Selberg weights on `BoundingSieve` | atlas-lean, `MathlibExt/NumberTheory/SelbergSieve.lean` | Read |
| Brun's theorem | atlas-lean, `brun_twin_prime_reciprocal_series_summable` | Read |
| Maynard–Tao prime clusters and bounded gaps, no numerical bound | formal-papers, `Nat.maynard_tao_admissible_prime_clusters` | Read |
| Maynard's `M₁₀₅ > 4` and `M₅ > 2` | atlas-lean, `four_lt_maynardM_105`, `two_lt_maynardM_five` | Read |
| Rényi's theorem: each large even `N` is `p + m` with `Ω m ≤ 8`, with a count; primes `p` with `Ω (p + 2) ≤ 13000` | goldbach-lean, `renyi8_fixedK`, `renyi8_fixedK_count` | Read |
| Bombieri–Vinogradov with the maximum over `y ≤ x`, for `ψ`, `θ` and `π` | goldbach-lean, `bombieriVinogradovMax`, `bvTheta`, `bvPi` | Read |
| Brun's theorem and the twin prime bound `C N / (log N) ^ 2`, for each even gap | goldbach-lean, `brun`, `twinUpper` | Read |
| Linear sieve of Iwaniec (1971) with the functions `F` and `f`, for a sequence `M` with `\|#M_d - y / d\| ≤ 1` only | iwaniec-linear-sieve, `theorem1_full` | Read |
| Infinitely many primes `p` with `Ω (p - 2)` odd, by the method of Chen's theorem | formal-math, `Green64.green_64` | Listed |

## Not found

A search of the four projects and of GitHub code search found no Lean proof of these
results. The search can miss a project.

- Chen's theorem in its classical form: every large even number is `p + P₂`, or
  infinitely many primes `p` have `p + 2 = P₂`.
- A numerical bound for prime gaps without a hypothesis. atlas-lean states the bounds
  600, 246, 240 and 186 as targets.
- The Barban–Davenport–Halberstam theorem.
- The linear sieve of Jurkat and Richert for a general density and remainder. atlas-lean
  states it as a target, `calzado_linear_sieve`. The iwaniec-linear-sieve result covers
  sequences that behave like an interval.

## Sources

| Project | Commit read |
|---|---|
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | `7308d778fb017668cbed66cd6ebb2cd693f6d181` |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (tag `v4.36.0`) |
| [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) | `f9e34da2475ade7d9ce7af74a1d17aef8d9713a4` |
| [jasondavies/iwaniec-linear-sieve](https://github.com/jasondavies/iwaniec-linear-sieve) | `84dfeff69393f31bbdcd126531f0ad8976069dad` |
| [sthubbar/goldbach-lean](https://github.com/sthubbar/goldbach-lean) | `c213f6f704d158d9d5dffed820cc0a3f1a15aa0b`, statement files of three entries |
| [inozemtsev/formal-math](https://github.com/inozemtsev/formal-math) | README of `proofs/green64` on 2026-12-11 |

## Notes on the built results

- The fundamental lemma needs 5 files of formal-papers and Mathlib. The files are
  `Defs`, `DualDensity`, `BetaSieve`, `BetaSieveLemma` and `FundamentalLemma` in
  `PaperLib/NumberTheory/Sieve/`.
- The Bombieri–Vinogradov theorem needs 19 files of formal-papers and 70 files of
  TauCeti.
- The dimension hypothesis is `Nat.IsOneSidedSieveDimension P g κ K`: for all
  `2 ≤ w ≤ z`, the product of `(1 - g p)⁻¹` over the primes `p ∣ P` with `w ≤ p < z` is
  at most `K (log z / log w) ^ κ`.
- The README of formal-papers says that its statements can differ from the mathematics
  that they name. A statement that this project uses must be read again here.

A scratch line. This pull request measures the CI time of a change to a document only.
