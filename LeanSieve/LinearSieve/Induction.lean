/-
Copyright (c) 2026 Oddur Sigurdsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oddur Sigurdsson
-/
module

public import LeanSieve.LinearSieve.Iterates
public import LeanSieve.LinearSieve.PartialSummation
public import LeanSieve.LinearSieve.Recursion

/-!
# The induction of the linear sieve

Let `P` be squarefree with all primes below `y`. Let `V u` be the product of `1 - g q` over
the primes `q ∣ P` below `u`. In the notation of the sources, `T_n (D, y)` is
`boundarySum upper P g D 2 (n - 1)`, where `upper` is true for odd `n`. This file bounds
`T_n (D, y)` with the function `f_n`, which is `sieveIter n`, and the weight `h`, which is
`weight`.

## Main results

* `sieveTau`: the numbers `τ_n`. `τ_1 = 3` and `τ_n = ρ * τ_(n-1) + 12 * (1 + ε) * α ^ (n - 2)`
  with `ρ = tauRatio ε = (1 + ε) * (α * (1 + ε) + 4 * ε)`. Here `α` is `weightConst`.
* `sum_sieveTau_le`: for `ρ < 1`, each partial sum of the `τ_n` is at most
  `tauSum ε = (3 + 12 * (1 + ε) / (1 - α)) / (1 - ρ)`.
* `tauRatio_lt_one`, `tauSum_le`: for `0 ≤ ε ≤ 1 / 200`, `ρ < 991 / 1000` and
  `tauSum ε ≤ 36000`.
* `boundarySum_le`: let `0 ≤ g p ≤ 1` for the primes of `P`, and let
  `V u ≤ (1 + ε) * V v * (log v / log u)` for `1 < u ≤ v ≤ y`. Let `s = log D / log y`. Then
  `T_n (D, y) ≤ V y * (f_n s + ε * τ_n * exp 2 * h s)` for odd `n` and `1 ≤ s`, and for even
  `n` and `2 ≤ s`.

## The hypothesis

The source has a constant `K` with `1 < K < 1 + ε` in the hypothesis. A bound with `K` gives
the bound with `1 + ε`, because `V v * (log v / log u)` is not negative. So the hypothesis
here has `1 + ε` and no `K`. The source has `g p < 1`. This file needs `g p ≤ 1` only.

## Sources

M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of Chen's theorem and
the linear sieve*, arXiv:2207.09452, Section 2.4, the lemma on `T_n (D, z)`. The proof here
follows the proof of that lemma, with these changes.

* That text has three cases: `n = 1`, then `s ≥ 3` or even `n`, then odd `n` and `s ≤ 3`.
  Here the two cases of the step are one. Let `c` be 2 for even `n` and 3 for odd `n`, let
  `σ = max s c` and let `log z = log D / σ`. Partial summation runs over the primes below `z`,
  and `V z ≤ (1 + ε) * V y * (σ / s)`. For `σ = s` this costs a factor `1 + ε` that the text
  does not lose.
* That text has the constants `κ` and `γ` on six ranges of `s`. Here the constants are `α`
  and 4 on the whole range. The bound `h (s - 1) ≤ exp (s₀ - 2) * h s` for
  `2 ≤ s ≤ s₀ + 0.2` in the first lemma of Section 2.3 of the text is false at `s₀ = 2` and
  `s = 2.2`. This file uses `weight_sub_one_le`.
* The numbers `τ_n` of the text depend on the constants `c_n` of a computation. Here `τ_n`
  has the constant `α` in each place, so the sum of the `τ_n` is larger than in the text.

The text takes the recursion, the partial summation and the case `n = 1` from Chapter 9 of
M. B. Nathanson, *Additive Number Theory: The Classical Bases*. This project did not read
that book. The three results are `boundarySum_succ`, `sum_mul_prod_mul_comp_le` and
`boundarySum_true_zero` of this project.
-/

@[expose] public section

namespace LeanSieve.LinearSieve

open Finset Real MeasureTheory

/-! ### Two bounds for the weight -/

/-- `h 2 ≤ s * h s` for `1 ≤ s ≤ 3`. This is `3 / s * h 2 ≤ 3 * h s` in the first lemma of
Section 2.3 of the source. -/
theorem weight_two_le_mul {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : weight 2 ≤ s * weight s := by
  rw [weight_of_le_two le_rfl]
  rcases le_total s 2 with h2 | h2
  · rw [weight_of_le_two h2]
    nlinarith [exp_pos (-2)]
  · rw [weight_of_two_le_of_le_three h2 h3]
    have hE : exp (-s) = exp (-2) * exp (-(s - 2)) := by
      rw [← exp_add]
      congr 1
      ring
    have hp := two_sub_le_mul_exp_neg (u := s - 2) (by linarith)
    have hx := exp_pos (-(s - 2))
    have h4 : 1 ≤ s * exp (-(s - 2)) := by nlinarith
    rw [hE]
    nlinarith [exp_pos (-2)]

/-- The weight at the left end of the integral of `f_n`, for each `n` and each `s` in the
domain of `f_n`. -/
theorem max_iterCut_mul_weight_le (n : ℕ) {s : ℝ} (hs : iterDom n ≤ s) :
    max s (iterCut n) * weight (max s (iterCut n) - 1) ≤ 4 * (s * weight s) := by
  have h1 := (one_le_iterDom n).trans hs
  have hw := weight_pos s
  have key : ∀ t : ℝ, 2 ≤ t → t * weight (t - 1) ≤ 4 * (t * weight t) := fun t ht => by
    have h := weight_sub_one_le ht
    have h3 : 4 * exp 1 / 3 * weight t ≤ 4 * weight t := by
      nlinarith [exp_one_lt_three, weight_pos t]
    nlinarith
  rcases le_total (iterCut n) s with hc | hc
  · rw [max_eq_left hc]
    exact key s ((two_le_iterCut n).trans hc)
  · rw [max_eq_right hc]
    by_cases hn : Even n
    · have e1 : iterCut n = 2 := by simp [iterCut, hn]
      have e2 : iterDom n = 2 := by simp [iterDom, hn]
      rw [e2] at hs
      rw [e1] at hc ⊢
      rw [le_antisymm hc hs]
      exact key 2 le_rfl
    · have e1 : iterCut n = 3 := by simp [iterCut, hn]
      rw [e1] at hc ⊢
      have h := weight_two_le_mul h1 hc
      rw [show (3 : ℝ) - 1 = 2 by norm_num]
      nlinarith [weight_pos 2]

/-! ### The numbers `τ_n` -/

/-- The factor `ρ` that one step of the induction loses. -/
noncomputable def tauRatio (ε : ℝ) : ℝ := (1 + ε) * (weightConst * (1 + ε) + 4 * ε)

/-- The numbers `τ_n` of the induction. The number `sieveTau ε 0` has no meaning. -/
noncomputable def sieveTau (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | n + 2 => tauRatio ε * sieveTau ε (n + 1) + 12 * (1 + ε) * weightConst ^ n

theorem sieveTau_one (ε : ℝ) : sieveTau ε 1 = 3 := by
  rw [sieveTau]

theorem sieveTau_add_two (ε : ℝ) (n : ℕ) : sieveTau ε (n + 2) =
    tauRatio ε * sieveTau ε (n + 1) + 12 * (1 + ε) * weightConst ^ n := by
  rw [sieveTau]

theorem tauRatio_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ tauRatio ε := by
  have := weightConst_pos
  unfold tauRatio
  positivity

theorem sieveTau_nonneg {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : 0 ≤ sieveTau ε n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sieveTau]
  | one => simp [sieveTau]
  | more n _ ih =>
    have := weightConst_pos
    have := tauRatio_nonneg hε
    rw [sieveTau_add_two]
    positivity

/-- The bound for the partial sums of the numbers `τ_n`. -/
noncomputable def tauSum (ε : ℝ) : ℝ :=
  (3 + 12 * (1 + ε) / (1 - weightConst)) / (1 - tauRatio ε)

/-- The partial sums of the `τ_n` have a bound that does not depend on the number of terms,
when `ρ < 1`. -/
theorem sum_sieveTau_le {ε : ℝ} (hε : 0 ≤ ε) (hρ : tauRatio ε < 1) (N : ℕ) :
    ∑ n ∈ range N, sieveTau ε (n + 1) ≤ tauSum ε := by
  rw [tauSum]
  have hα0 := weightConst_pos
  have hα1 := weightConst_lt_one
  have hρ0 := tauRatio_nonneg hε
  set B := (3 + 12 * (1 + ε) / (1 - weightConst)) / (1 - tauRatio ε) with hB
  have hB0 : 0 ≤ B := div_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by positivity) (by linarith))) (by linarith)
  have hBeq : 3 + 12 * (1 + ε) / (1 - weightConst) = B * (1 - tauRatio ε) := by
    rw [hB, div_mul_cancel₀ _ (by linarith : (1 - tauRatio ε) ≠ 0)]
  induction N with
  | zero => simpa using hB0
  | succ N ih =>
    have hgeom : ∑ n ∈ range N, weightConst ^ n ≤ 1 / (1 - weightConst) := by
      rw [geom_sum_eq hα1.ne, le_div_iff₀ (by linarith)]
      have h1 : 0 ≤ weightConst ^ N := by positivity
      have h2 : (weightConst ^ N - 1) / (weightConst - 1) * (1 - weightConst) =
          1 - weightConst ^ N := by
        have h3 : weightConst - 1 ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hsucc : ∑ n ∈ range N, sieveTau ε (n + 1 + 1) =
        tauRatio ε * ∑ n ∈ range N, sieveTau ε (n + 1) +
          12 * (1 + ε) * ∑ n ∈ range N, weightConst ^ n := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => sieveTau_add_two ε n
    rw [sum_range_succ', hsucc, zero_add, sieveTau_one]
    have h1 := mul_le_mul_of_nonneg_left ih hρ0
    have h2 := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 12 * (1 + ε))
    have h3 : 12 * (1 + ε) * (1 / (1 - weightConst)) = 12 * (1 + ε) / (1 - weightConst) := by
      ring
    nlinarith

/-- For `0 ≤ ε ≤ 1 / 200` the factor `ρ` is below 1. -/
theorem tauRatio_lt_one {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) : tauRatio ε < 991 / 1000 := by
  have hα0 := weightConst_pos
  have hα := weightConst_lt
  unfold tauRatio
  have h1 : weightConst * (1 + ε) + 4 * ε < 961 / 1000 * (1 + 1 / 200) + 4 * (1 / 200) := by
    nlinarith
  nlinarith

/-- For `0 ≤ ε ≤ 1 / 200` the bound for the partial sums is at most `36000`. -/
theorem tauSum_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) : tauSum ε ≤ 36000 := by
  have hα := weightConst_lt
  have hρ := tauRatio_lt_one hε hε'
  rw [tauSum, div_le_iff₀ (by linarith)]
  have h1 : 12 * (1 + ε) / (1 - weightConst) ≤ 12 * (1 + 1 / 200) / (39 / 1000) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  nlinarith

/-! ### Partial summation for `f_n` and the weight -/

/-- Partial summation over the primes below `z` for the function `f_n + c * h` of
`log D / log p - 1`. The integral of the bound is over `(σ, ∞)` with `σ = log D / log z`. -/
theorem sum_mul_prod_mul_sieveIter_le {S : Finset ℕ} {g : ℕ → ℝ} {a z D ε c : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε : 0 ≤ ε) (hc : 0 ≤ c) (ha : 1 < a) (haz : a ≤ z) (hD : 1 < D)
    (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < z) (hg : ∀ p ∈ S, g p ≤ 1)
    (hσ : iterDom n + 1 ≤ log D / log z)
    (hV : ∀ u ∈ Set.Icc a z, ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
      (1 + ε) * (∏ q ∈ S, (1 - g q)) * (log z / log u)) :
    ∑ p ∈ S, g p * (∏ q ∈ S with q < p, (1 - g q)) *
        (sieveIter n (log D / log p - 1) + c * weight (log D / log p - 1)) ≤
      (∏ q ∈ S, (1 - g q)) *
        (ε * (sieveIter n (log D / log z - 1) + c * weight (log D / log z - 1)) +
          (1 + ε) / (log D / log z) *
            ((∫ t in Set.Ioi (log D / log z), sieveIter n (t - 1)) +
              c * weightTail (log D / log z))) := by
  have hdom := one_le_iterDom n
  have hlogD : 0 < log D := log_pos hD
  have hlogz : 0 < log z := log_pos (ha.trans_le haz)
  have hloga : 0 < log a := log_pos ha
  set σ := log D / log z with hσdef
  have hσ0 : 0 < σ := by linarith
  have hσb : σ ≤ log D / log a :=
    div_le_div_of_nonneg_left hlogD.le hloga (log_le_log (by linarith) haz)
  have hsub : Set.Icc (σ - 1) (log D / log a - 1) ⊆ Set.Ioi 0 := fun t ht =>
    Set.mem_Ioi.2 (by linarith [ht.1])
  have hV0 : 0 ≤ ∏ q ∈ S, (1 - g q) := prod_nonneg fun q hq => sub_nonneg.2 (hg q hq)
  have h := sum_mul_prod_mul_comp_le (Φ := fun t => sieveIter n t + c * weight t)
    (K := 1 + ε) ha haz hD hS hg
    (fun u hu v hv huv => add_le_add (antitoneOn_sieveIter hn (hsub hu) (hsub hv) huv)
      (mul_le_mul_of_nonneg_left (weight_antitone huv) hc))
    (((continuousOn_sieveIter hn).mono hsub).add
      (continuous_weight.continuousOn.const_mul c))
    (fun t ht => add_nonneg (sieveIter_nonneg hn (hsub ht))
      (mul_nonneg hc (weight_pos t).le)) hV
  -- The integral over the interval is at most the integral over the half-line.
  have hfi : IntegrableOn (fun t => sieveIter n (t - 1)) (Set.Ioi σ) :=
    integrableOn_sieveIter_sub_one hn hσ
  have hwi : IntegrableOn (fun t => c * weight (t - 1)) (Set.Ioi σ) :=
    (integrableOn_weight_sub 1 σ).const_mul c
  have hint : ∫ t in σ..(log D / log a), (sieveIter n (t - 1) + c * weight (t - 1)) ≤
      (∫ t in Set.Ioi σ, sieveIter n (t - 1)) + c * weightTail σ := by
    rw [intervalIntegral.integral_of_le hσb, weightTail, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hfi hwi]
    refine setIntegral_mono_set (hfi.add hwi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    exact add_nonneg (sieveIter_nonneg hn (by linarith [Set.mem_Ioi.1 ht]))
      (mul_nonneg hc (weight_pos _).le)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hV0)
  have hcoef : (1 + ε) * (log z / log D) = (1 + ε) / σ := by
    rw [hσdef]
    field_simp
  rw [hcoef, add_sub_cancel_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hint (div_nonneg (by linarith) hσ0.le))

/-! ### The induction -/

/-- The condition `r ^ 3 < D` of the upper sieve, with logarithms. -/
theorem rpow_two_add_one_lt_iff {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    r ^ ((2 : ℝ) + 1) < D ↔ 3 * log r < log D := by
  rw [← log_lt_log_iff (rpow_pos_of_pos hr _) hD, log_rpow hr]
  norm_num

/-- The case `n = 1` of the induction: `T_1 (D, y) ≤ V y * (f_1 s + 3 * ε * exp 2 * h s)` for
`1 ≤ s`. -/
theorem boundarySum_zero_le {P : ℕ} {g : ℕ → ℝ} {ε y D : ℝ} (hε : 0 ≤ ε)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : 1 ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    boundarySum true P g D 2 0 ≤ (∏ q ∈ P.primeFactors, (1 - g q)) *
      (sieveIter 1 (log D / log y) + ε * sieveTau ε 1 * exp 2 * weight (log D / log y)) := by
  have hly : 0 < log y := log_pos (by linarith)
  set s := log D / log y with hsdef
  have hs0 : 0 < s := by linarith
  have hlD : log D = s * log y := by rw [hsdef, div_mul_cancel₀ _ hly.ne']
  set V := ∏ q ∈ P.primeFactors, (1 - g q) with hVdef
  have hV0 : 0 ≤ V := prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hpos : ∀ q ∈ P.primeFactors, (0 : ℝ) < q := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have hw0 := weight_pos s
  rw [boundarySum_true_zero P hg.1 D (by norm_num), sieveTau_one, sieveIter_one]
  rcases le_total 3 s with h3 | h3
  · have hall : ∀ q ∈ P.primeFactors, (q : ℝ) ^ ((2 : ℝ) + 1) < D := fun q hq => by
      rw [rpow_two_add_one_lt_iff (hpos q hq) hD, hlD]
      have := log_lt_log (hpos q hq) (hPy q hq)
      nlinarith
    rw [filter_true_of_mem hall, sub_self]
    refine mul_nonneg hV0 (add_nonneg (div_nonneg (sub_nonneg.2 (min_le_right _ _)) hs0.le) ?_)
    have := exp_pos 2
    positivity
  · set z := exp (log D / 3) with hzdef
    have hlz : log z = log D / 3 := log_exp _
    have hz1 : 1 < z := one_lt_exp_iff.2 (by rw [hlD]; positivity)
    have hzy : z ≤ y := calc
      z ≤ exp (log y) := exp_le_exp.2 (by rw [hlD]; nlinarith)
      _ = y := exp_log (by linarith)
    have hfilter : P.primeFactors.filter (fun q : ℕ => (q : ℝ) ^ ((2 : ℝ) + 1) < D) =
        P.primeFactors.filter (fun q : ℕ => (q : ℝ) < z) := filter_congr fun q hq => by
      rw [rpow_two_add_one_lt_iff (hpos q hq) hD, ← log_lt_log_iff (hpos q hq) (exp_pos _), hlz]
      constructor <;> intro h <;> linarith
    have h := hV z y hz1 hzy le_rfl
    have hratio : log y / log z = 3 / s := by
      rw [hlz, hlD]
      field_simp
    rw [filter_true_of_mem hPy, hratio] at h
    have hw := weight_two_le_mul hs h3
    rw [weight_of_le_two le_rfl] at hw
    have hE : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
    have h1s : 1 / s ≤ exp 2 * weight s := by
      rw [div_le_iff₀ hs0]
      nlinarith [exp_pos 2]
    have e : (3 - s) / s = 3 / s - 1 := by field_simp
    have h3s : 3 / s ≤ 3 * (exp 2 * weight s) := by
      rw [show (3 : ℝ) / s = 3 * (1 / s) by ring]
      linarith
    have h5 : V * (ε * (3 / s)) ≤ V * (ε * (3 * (exp 2 * weight s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3s hε) hV0
    rw [hfilter, min_eq_left h3, e]
    rw [← hVdef] at h ⊢
    linarith

/-- The first half of the step of the induction: the recursion, the hypothesis `ih` for each
prime `r` of the recursion, and partial summation. Here `σ = max s c`, where `c` is 2 for
even `n` and 3 for odd `n`, and the bound has the primes below `z` with
`log z = log D / σ`. -/
theorem boundarySum_succ_le_tail {P : ℕ} {g : ℕ → ℝ} {ε y D : ℝ} {m : ℕ} (hε : 0 ≤ ε)
    (hP : Squarefree P) (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : iterDom (m + 2) ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u))
    (ih : ∀ r ∈ P.primeFactors, iterDom (m + 1) ≤ log (D / r) / log r →
      boundarySum (decide (Even m)) (∏ q ∈ P.primeFactors with q < r, q) g (D / r) 2 m ≤
        (∏ q ∈ P.primeFactors with q < r, (1 - g q)) *
          (sieveIter (m + 1) (log (D / r) / log r) +
            ε * sieveTau ε (m + 1) * exp 2 * weight (log (D / r) / log r))) :
    boundarySum (decide (Even (m + 1))) P g D 2 (m + 1) ≤
      (∏ q ∈ P.primeFactors.filter (fun q : ℕ =>
          (q : ℝ) < exp (log D / max (log D / log y) (iterCut (m + 2)))), (1 - g q)) *
        (ε * (sieveIter (m + 1) (max (log D / log y) (iterCut (m + 2)) - 1) +
            ε * sieveTau ε (m + 1) * exp 2 *
              weight (max (log D / log y) (iterCut (m + 2)) - 1)) +
          (1 + ε) / max (log D / log y) (iterCut (m + 2)) *
            ((∫ t in Set.Ioi (max (log D / log y) (iterCut (m + 2))),
                sieveIter (m + 1) (t - 1)) +
              ε * sieveTau ε (m + 1) * exp 2 *
                weightTail (max (log D / log y) (iterCut (m + 2))))) := by
  have hly : 0 < log y := log_pos (by linarith)
  have hdom := one_le_iterDom (m + 2)
  have hcd : iterCut (m + 2) = iterDom (m + 1) + 1 := iterCut_succ (m + 1)
  have hdom' := one_le_iterDom (m + 1)
  set s := log D / log y with hsdef
  have hs0 : 0 < s := by linarith
  have hlD : log D = s * log y := by rw [hsdef, div_mul_cancel₀ _ hly.ne']
  have hlD0 : 0 < log D := by rw [hlD]; positivity
  have hD1 : 1 < D := by
    by_contra h
    linarith [log_nonpos hD.le (not_lt.1 h)]
  set σ := max s (iterCut (m + 2)) with hσdef
  have hσs : s ≤ σ := le_max_left _ _
  have hσc : iterCut (m + 2) ≤ σ := le_max_right _ _
  have hσ0 : 0 < σ := by linarith
  set z := exp (log D / σ) with hzdef
  have hlz : log z = log D / σ := log_exp _
  have hz1 : 1 < z := one_lt_exp_iff.2 (by positivity)
  have hzy : z ≤ y := calc
    z ≤ exp (log y) := exp_le_exp.2 (by
      rw [hlD, div_le_iff₀ hσ0]
      nlinarith [mul_le_mul_of_nonneg_right hσs hly.le])
    _ = y := exp_log (by linarith)
  have hσz : log D / log z = σ := by
    rw [hlz]
    field_simp
  have hpos : ∀ q ∈ P.primeFactors, (0 : ℝ) < q := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have h2 : ∀ q ∈ P.primeFactors, (2 : ℝ) ≤ q := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  have hlogpos : ∀ q ∈ P.primeFactors, 0 < log (q : ℝ) := fun q hq =>
    log_pos (by linarith [h2 q hq])
  -- The primes of the recursion are the primes below `z`.
  have hfilter : ∀ r ∈ P.primeFactors,
      ((decide (Even (m + 1)) = true → (r : ℝ) ^ ((2 : ℝ) + 1) < D) ↔ (r : ℝ) < z) := by
    intro r hr
    have hr0 := hpos r hr
    have hlr := hlogpos r hr
    have hlry : log r < log y := log_lt_log hr0 (hPy r hr)
    have hsr : s * log r < log D := by
      rw [hlD]
      exact mul_lt_mul_of_pos_left hlry hs0
    have hz : (r : ℝ) < z ↔ σ * log r < log D := by
      rw [← log_lt_log_iff hr0 (exp_pos _), hlz, lt_div_iff₀ hσ0, mul_comm]
    rw [hz, decide_eq_true_eq]
    by_cases hpar : Even (m + 1)
    · have hpar2 : ¬ Even (m + 2) := by
        rw [show m + 2 = m + 1 + 1 from rfl, Nat.even_add_one]
        exact not_not.2 hpar
      have hc : iterCut (m + 2) = 3 := by simp [iterCut, hpar2]
      rw [rpow_two_add_one_lt_iff hr0 hD]
      simp only [hpar, true_imp_iff]
      constructor
      · intro h3
        rw [hσdef, hc]
        rcases le_total s 3 with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      · intro h
        have h4 : 3 * log r ≤ σ * log r := mul_le_mul_of_nonneg_right (hc ▸ hσc) hlr.le
        linarith
    · have hpar2 : Even (m + 2) := by
        rw [show m + 2 = m + 1 + 1 from rfl, Nat.even_add_one]
        exact hpar
      have hc : iterCut (m + 2) = 2 := by simp [iterCut, hpar2]
      have hd : iterDom (m + 2) = 2 := by simp [iterDom, hpar2]
      simp only [hpar, false_imp_iff, true_iff]
      rw [hσdef, hc, max_eq_left (hd ▸ hs)]
      exact hsr
  set S := P.primeFactors.filter (fun r : ℕ => (r : ℝ) < z) with hSdef
  have hSfilter : P.primeFactors.filter
      (fun r : ℕ => decide (Even (m + 1)) = true → (r : ℝ) ^ ((2 : ℝ) + 1) < D) = S :=
    filter_congr hfilter
  have hbang : (!decide (Even (m + 1))) = decide (Even m) := by
    by_cases h : Even m <;> simp [Nat.even_add_one, h]
  rw [boundarySum_succ hP hg D 2 m, hSfilter, hbang]
  set c := ε * sieveTau ε (m + 1) * exp 2 with hcdef
  have hτ0 := sieveTau_nonneg hε (m + 1)
  have hE0 := exp_pos 2
  have hc0 : 0 ≤ c := by positivity
  -- The induction hypothesis for each prime of the recursion.
  have hlogr : ∀ r ∈ S, log (D / r) / log r = log D / log r - 1 := fun r hr => by
    have hrP := (mem_filter.1 hr).1
    rw [log_div hD.ne' (hpos r hrP).ne', sub_div, div_self (hlogpos r hrP).ne']
  have hrσ : ∀ r ∈ S, σ < log D / log r := fun r hr => by
    have hrP := (mem_filter.1 hr).1
    have h : log r < log D / σ := by
      rw [← hlz]
      exact log_lt_log (hpos r hrP) (mem_filter.1 hr).2
    rw [lt_div_iff₀ hσ0] at h
    rw [lt_div_iff₀ (hlogpos r hrP)]
    linarith [mul_comm σ (log (r : ℝ))]
  have hstep1 : ∑ r ∈ S, g r * boundarySum (decide (Even m))
        (∏ q ∈ P.primeFactors with q < r, q) g (D / r) 2 m ≤
      ∑ r ∈ S, g r * (∏ q ∈ S with q < r, (1 - g q)) *
        (sieveIter (m + 1) (log D / log r - 1) + c * weight (log D / log r - 1)) := by
    refine sum_le_sum fun r hr => ?_
    have hrP := (mem_filter.1 hr).1
    have hSr : S.filter (· < r) = P.primeFactors.filter (· < r) := by
      rw [hSdef, filter_filter]
      refine filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      exact lt_trans (Nat.cast_lt.2 h) (mem_filter.1 hr).2
    have h := ih r hrP (by rw [hlogr r hr]; linarith [hrσ r hr])
    rw [hlogr r hr] at h
    rw [hSr, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (hgp r hrP).1
  -- Partial summation over the primes below `z`.
  have hstep2 := sum_mul_prod_mul_sieveIter_le (S := S) (g := g) (a := min 2 z) (z := z)
    (D := D) (n := m + 1) (c := c) (by lia) hε hc0 (lt_min (by norm_num) hz1)
    (min_le_right _ _) hD1
    (fun p hp => ⟨(min_le_left _ _).trans (h2 p (mem_filter.1 hp).1), (mem_filter.1 hp).2⟩)
    (fun p hp => (hgp p (mem_filter.1 hp).1).2) (by rw [hσz]; linarith)
    (fun u hu => by
      have hSu : S.filter (fun q : ℕ => (q : ℝ) < u) =
          P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u) := by
        rw [hSdef, filter_filter]
        exact filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨h.trans_le hu.2, h⟩⟩
      rw [hSu]
      exact hV u z ((lt_min (by norm_num) hz1).trans_le hu.1) hu.2 hzy)
  rw [hσz] at hstep2
  exact hstep1.trans hstep2

/-- The arithmetic of the step: the four terms of the bound give `ρ * τ_(n-1)` and
`12 * (1 + ε) * α ^ (n - 2)`. -/
theorem step_arithmetic {ε α E A τ h F : ℝ} (hε : 0 ≤ ε) (hα1 : α ≤ 1) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hF : F ≤ 2 * E * (A * α) * h) :
    (1 + ε) * (ε * ((2 * E * A + ε * τ * E) * (4 * h)) +
        (1 + ε) * (F + ε * τ * E * (α * h))) ≤
      F + ε * ((1 + ε) * (α * (1 + ε) + 4 * ε) * τ + 12 * (1 + ε) * A) * E * h := by
  have hF2 := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ ε * (2 + ε))
  have hlast : 0 ≤ ε * E * h * A * (4 * (1 + ε) - 2 * (2 + ε) * α) :=
    mul_nonneg (by positivity) (by nlinarith)
  linear_combination hF2 + hlast

/-- The step of the induction. The hypothesis `ih` is the bound for `T_(n-1) (D / r, r)` for
each prime `r` of `P`. -/
theorem boundarySum_succ_le {P : ℕ} {g : ℕ → ℝ} {ε y D : ℝ} {m : ℕ} (hε : 0 ≤ ε)
    (hP : Squarefree P) (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : iterDom (m + 2) ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u))
    (ih : ∀ r ∈ P.primeFactors, iterDom (m + 1) ≤ log (D / r) / log r →
      boundarySum (decide (Even m)) (∏ q ∈ P.primeFactors with q < r, q) g (D / r) 2 m ≤
        (∏ q ∈ P.primeFactors with q < r, (1 - g q)) *
          (sieveIter (m + 1) (log (D / r) / log r) +
            ε * sieveTau ε (m + 1) * exp 2 * weight (log (D / r) / log r))) :
    boundarySum (decide (Even (m + 1))) P g D 2 (m + 1) ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (sieveIter (m + 2) (log D / log y) +
          ε * sieveTau ε (m + 2) * exp 2 * weight (log D / log y)) := by
  have htail := boundarySum_succ_le_tail hε hP hg hgp hPy hy hD hs hV ih
  have hly : 0 < log y := log_pos (by linarith)
  have hcut2 := two_le_iterCut (m + 2)
  have hdom := one_le_iterDom (m + 2)
  have hcd : iterCut (m + 2) = iterDom (m + 1) + 1 := iterCut_succ (m + 1)
  set s := log D / log y with hsdef
  have hs0 : 0 < s := by linarith
  have hlD : log D = s * log y := by rw [hsdef, div_mul_cancel₀ _ hly.ne']
  have hlD0 : 0 < log D := by rw [hlD]; positivity
  set σ := max s (iterCut (m + 2)) with hσdef
  have hσs : s ≤ σ := le_max_left _ _
  have hσc : iterCut (m + 2) ≤ σ := le_max_right _ _
  have hσ0 : 0 < σ := by linarith
  set z := exp (log D / σ) with hzdef
  have hlz : log z = log D / σ := log_exp _
  have hz1 : 1 < z := one_lt_exp_iff.2 (by positivity)
  have hzy : z ≤ y := calc
    z ≤ exp (log y) := exp_le_exp.2 (by
      rw [hlD, div_le_iff₀ hσ0]
      nlinarith [mul_le_mul_of_nonneg_right hσs hly.le])
    _ = y := exp_log (by linarith)
  set τ := sieveTau ε (m + 1) with hτdef
  have hτ0 : 0 ≤ τ := sieveTau_nonneg hε (m + 1)
  have hE0 := exp_pos 2
  set V := ∏ q ∈ P.primeFactors, (1 - g q) with hVdef
  have hV0 : 0 ≤ V := prod_nonneg fun q hq => sub_nonneg.2 (hgp q hq).2
  have hVz : ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < z), (1 - g q) ≤
      (1 + ε) * V * (σ / s) := by
    have h := hV z y hz1 hzy le_rfl
    have hratio : log y / log z = σ / s := by
      rw [hlz, hlD]
      field_simp
    rwa [filter_true_of_mem hPy, hratio] at h
  set h := weight s with hhdef
  have hh0 : 0 < h := weight_pos s
  set F := sieveIter (m + 2) s with hFdef
  set I := ∫ t in Set.Ioi σ, sieveIter (m + 1) (t - 1) with hIdef
  set H := weightTail σ with hHdef
  set A := weightConst ^ m with hAdef
  have hα0 := weightConst_pos
  have hα1 := weightConst_lt_one
  have hA0 : 0 ≤ A := by positivity
  have hI : I = s * F := by
    rw [hFdef, sieveIter_add_two m s, mul_div_cancel₀ _ hs0.ne']
  have hF0 : 0 ≤ F := sieveIter_nonneg (by lia) hs0
  have hFle : F ≤ 2 * exp 2 * (A * weightConst) * h := by
    have := sieveIter_le (n := m + 2) (by lia) hs
    rwa [show m + 2 - 1 = m + 1 from rfl, pow_succ] at this
  have hH0 : 0 ≤ H := weightTail_nonneg σ
  have hH : H ≤ weightConst * (s * h) := weightTail_max_le hs
  have hΦ : sieveIter (m + 1) (σ - 1) ≤ 2 * exp 2 * A * weight (σ - 1) := by
    have := sieveIter_le (n := m + 1) (by lia) (s := σ - 1) (by linarith)
    rwa [show m + 1 - 1 = m from rfl] at this
  have hΦ0 : 0 ≤ sieveIter (m + 1) (σ - 1) := sieveIter_nonneg (by lia) (by linarith)
  have hW : σ * weight (σ - 1) ≤ 4 * (s * h) := max_iterCut_mul_weight_le (m + 2) hs
  have hw0 := weight_pos (σ - 1)
  set X := ε * (sieveIter (m + 1) (σ - 1) + ε * τ * exp 2 * weight (σ - 1)) +
    (1 + ε) / σ * (I + ε * τ * exp 2 * H) with hXdef
  have hX0 : 0 ≤ X := by
    have hI0 : 0 ≤ I := by rw [hI]; positivity
    positivity
  have hXle : σ / s * X ≤ ε * ((2 * exp 2 * A + ε * τ * exp 2) * (4 * h)) +
      (1 + ε) * (F + ε * τ * exp 2 * (weightConst * h)) := by
    have e : σ / s * X =
        ε * ((sieveIter (m + 1) (σ - 1) + ε * τ * exp 2 * weight (σ - 1)) * σ / s) +
          (1 + ε) * (I / s + ε * τ * exp 2 * (H / s)) := by
      rw [hXdef]
      field_simp
    have p1 : (sieveIter (m + 1) (σ - 1) + ε * τ * exp 2 * weight (σ - 1)) * σ / s ≤
        (2 * exp 2 * A + ε * τ * exp 2) * (4 * h) := by
      rw [div_le_iff₀ hs0]
      calc (sieveIter (m + 1) (σ - 1) + ε * τ * exp 2 * weight (σ - 1)) * σ
          ≤ (2 * exp 2 * A + ε * τ * exp 2) * weight (σ - 1) * σ :=
            mul_le_mul_of_nonneg_right (by linarith) hσ0.le
        _ = (2 * exp 2 * A + ε * τ * exp 2) * (σ * weight (σ - 1)) := by ring
        _ ≤ (2 * exp 2 * A + ε * τ * exp 2) * (4 * (s * h)) :=
            mul_le_mul_of_nonneg_left hW (by positivity)
        _ = (2 * exp 2 * A + ε * τ * exp 2) * (4 * h) * s := by ring
    have p2 : I / s = F := by
      rw [hI, mul_div_cancel_left₀ _ hs0.ne']
    have p3 : H / s ≤ weightConst * h := by
      rw [div_le_iff₀ hs0]
      linarith
    rw [e, p2]
    exact add_le_add (mul_le_mul_of_nonneg_left p1 hε)
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left p3 (by positivity))) (by linarith))
  calc boundarySum (decide (Even (m + 1))) P g D 2 (m + 1)
      ≤ (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < z), (1 - g q)) * X := htail
    _ ≤ (1 + ε) * V * (σ / s) * X := mul_le_mul_of_nonneg_right hVz hX0
    _ = V * ((1 + ε) * (σ / s * X)) := by ring
    _ ≤ V * ((1 + ε) * (ε * ((2 * exp 2 * A + ε * τ * exp 2) * (4 * h)) +
          (1 + ε) * (F + ε * τ * exp 2 * (weightConst * h)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXle (by linarith)) hV0
    _ ≤ V * (F + ε * sieveTau ε (m + 2) * exp 2 * h) := by
        refine mul_le_mul_of_nonneg_left ?_ hV0
        rw [sieveTau_add_two, tauRatio]
        exact step_arithmetic hε hα1.le hE0.le hA0 hh0.le hFle

/-- The induction of the linear sieve. Let all primes of the squarefree `P` be below `y`, let
`0 ≤ g p ≤ 1` for these primes, and let `V u ≤ (1 + ε) * V v * (log v / log u)` for
`1 < u ≤ v ≤ y`, where `V u` is the product of `1 - g q` over the primes `q ∣ P` below `u`.
Let `s = log D / log y`, with `1 ≤ s` for even `m` and `2 ≤ s` for odd `m`. Then
`boundarySum upper P g D 2 m ≤ V y * (f_(m+1) s + ε * τ_(m+1) * exp 2 * h s)`, where `upper`
is true for even `m`. In the notation of the source, the left side is `T_(m+1) (D, y)`. -/
theorem boundarySum_le {g : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) {P : ℕ} {y D : ℝ}
    (hP : Squarefree P) (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) (hPy : ∀ p ∈ P.primeFactors, (p : ℝ) < y)
    (hy : 2 ≤ y) (hD : 0 < D) (hs : iterDom (m + 1) ≤ log D / log y)
    (hV : ∀ u v : ℝ, 1 < u → u ≤ v → v ≤ y →
      ∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q) ≤
        (1 + ε) * (∏ q ∈ P.primeFactors.filter (fun q : ℕ => (q : ℝ) < v), (1 - g q)) *
          (log v / log u)) :
    boundarySum (decide (Even m)) P g D 2 m ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        (sieveIter (m + 1) (log D / log y) +
          ε * sieveTau ε (m + 1) * exp 2 * weight (log D / log y)) := by
  induction m generalizing P y D with
  | zero =>
    have h1 : iterDom (0 + 1) = 1 := by simp [iterDom]
    have hd : decide (Even 0) = true := by simp
    rw [h1] at hs
    rw [hd]
    exact boundarySum_zero_le hε hg hgp hPy hy hD hs hV
  | succ m ih =>
    refine boundarySum_succ_le hε hP hg hgp hPy hy hD hs hV fun r hr hsr => ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hdvd : ∏ q ∈ P.primeFactors with q < r, q ∣ P :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
        (Nat.prod_primeFactors_of_squarefree hP).dvd
    have hpf : (∏ q ∈ P.primeFactors with q < r, q).primeFactors =
        P.primeFactors.filter (· < r) :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1
    have hfu : ∀ u : ℝ, u ≤ r → (P.primeFactors.filter (· < r)).filter
        (fun q : ℕ => (q : ℝ) < u) = P.primeFactors.filter (fun q : ℕ => (q : ℝ) < u) := by
      intro u hu
      rw [filter_filter]
      exact filter_congr fun q _ =>
        ⟨fun h => h.2, fun h => ⟨Nat.cast_lt.1 (h.trans_le hu), h⟩⟩
    have h := ih (P := ∏ q ∈ P.primeFactors with q < r, q) (y := r) (D := D / r)
      (hP.squarefree_of_dvd hdvd)
      ⟨hg.1, fun a b ha hb hab => hg.2 (ha.trans hdvd) (hb.trans hdvd) hab⟩
      (fun p hp => hgp p (by rw [hpf] at hp; exact (mem_filter.1 hp).1))
      (fun p hp => by rw [hpf] at hp; exact Nat.cast_lt.2 (mem_filter.1 hp).2)
      (by exact_mod_cast hrp.two_le) (div_pos hD (by exact_mod_cast hrp.pos)) hsr
      (fun u v hu huv hv => by
        rw [hpf, hfu u (huv.trans hv), hfu v hv]
        exact hV u v hu huv (hv.trans (hPy r hr).le))
    rwa [hpf] at h

end LeanSieve.LinearSieve
