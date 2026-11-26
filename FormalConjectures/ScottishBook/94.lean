/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 94 (Z. Łomnicki, S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 94 and Ulam's
  addendum (proved by S. Bochner in April 1936).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 177–179: the problem
  (p. 177) and K. L. Chung's commentary from the 1981 edition (pp. 178–179), with a probabilistic
  reformulation and Bochner's explicit formula.
- [Bo36] S. Bochner, *A converse of Poisson's theorem in the theory of probability*, Ann. of Math.
  (2) 37 (1936), 816–822, doi:10.2307/1968620 (JFM 62.0595.01).

The problem asks to prove that, when `kₙ / n → t < 1`, a limit of integrals of
`x₁ ⋯ x_{kₙ} (1 - x_{kₙ+1}) ⋯ (1 - xₙ)` over the part of the cube `[0, 1]ⁿ` where the mean
`(x₁ + ⋯ + xₙ) / n` is at most `p` is `0` below a threshold and `1` above it. The printed formula
(an iterated integral over the slices `x₁ + ⋯ + xₙ = n p`) has no normalising factor (without one
the integrals tend to `0` for every `p`), and its threshold is `t` itself. By the coarea formula the
iterated integral equals the integral over the region `{x₁ + ⋯ + xₙ ≤ n P}` up to a factor depending
only on `n`, which the normalisation removes, so we integrate over the region.

Modelling choices. We state the version made precise in Chung's commentary, which agrees with the
JFM review of [Bo36]: think of independent pairs `(ξᵢ, Xᵢ)` with `ξᵢ` uniform on `[0, 1]` and
`Xᵢ = 1` with probability `ξᵢ`. Then `2ⁿ` times the integral is the conditional probability that the
mean of the `ξᵢ` is at most `p`, given `X₁ + ⋯ + Xₙ = kₙ`; given that, the `ξᵢ` have conditional
means `2/3` (where `Xᵢ = 1`) and `1/3` (where `Xᵢ = 0`), so the threshold is `(1 + t) / 3`, which
equals the printed threshold `t` only for `t = 1/2`; the printed threshold is false in general
(`variants.printed_threshold`). Nothing is claimed at the threshold: the commentary assigns the
limit `0` there, but when `kₙ - t n = o(√n)` the central limit theorem gives `1/2` (exactly `1/2`
for every `n = 2m`, `kₙ = m`, `p = 1/2`: `variants.at_threshold`), and in general the limit need
not exist. We assume `kₙ ≤ n` (weaker than the problem's `kₙ < n`); the hypothesis `t < 1` is kept
from the problem although the result holds for `t = 1` (the proof does not use it).
-/

@[expose] public section

namespace ScottishBook94

open MeasureTheory Filter Topology

/-- The weight `x₁ ⋯ x_k (1 - x_{k+1}) ⋯ (1 - xₙ)` (coordinates indexed from `0`). -/
noncomputable def weight (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, if (i : ℕ) < k then x i else 1 - x i

/-- `2ⁿ` times the integral of the weight over `{x ∈ [0, 1]ⁿ : x₁ + ⋯ + xₙ ≤ p n}`; it equals `1`
for `p ≥ 1` (`normalizedIntegral_of_one_le`). -/
noncomputable def normalizedIntegral (n k : ℕ) (p : ℝ) : ℝ :=
  2 ^ n * ∫ x in {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ p * n}, weight n k x

/--
If `kₙ / n → t < 1`, then the normalised integrals tend to `0` for `p < (1 + t) / 3` and to `1` for
`p > (1 + t) / 3` (Bochner, proved in April 1936 according to Ulam's addendum; formula and threshold
from Chung's commentary and the JFM review of [Bo36]).
-/
@[category research solved, AMS 26 60]
theorem scottish_book_94 (k : ℕ → ℕ) (t : ℝ) (hk : ∀ n, k n ≤ n) (ht1 : t < 1)
    (ht : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t)) (p : ℝ) :
    (p < (1 + t) / 3 → Tendsto (fun n ↦ normalizedIntegral n (k n) p) atTop (𝓝 0)) ∧
      ((1 + t) / 3 < p → Tendsto (fun n ↦ normalizedIntegral n (k n) p) atTop (𝓝 1)) := by
  sorry

/--
With the printed threshold `t` the claim is false: for `kₙ = 0` (so `t = 0`) and `p = 1/6` the
normalised integrals tend to `0`, not to `1` (Bochner's threshold is `1/3`).
-/
@[category research solved, AMS 26 60]
theorem scottish_book_94.variants.printed_threshold :
    ¬ ∀ (k : ℕ → ℕ) (t : ℝ), (∀ n, k n ≤ n) → t < 1 →
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t) → ∀ p, t < p →
        Tendsto (fun n ↦ normalizedIntegral n (k n) p) atTop (𝓝 1) := by
  sorry

/--
A rate of convergence. Ulam's addendum says that Bochner also gave the order of convergence; the
bound here is ours (Chebyshev's inequality) and is not sharp, the true rate being exponential in
`n` for fixed `δ` (Hoeffding's inequality). For `k ≤ n` and `δ > 0` the value is at most
`1 / (18 δ² n)` when `p` is at least `δ` below `(n + k) / (3 n)`, and at least
`1 - 1 / (18 δ² n)` when `p` is at least `δ` above it.
-/
@[category research solved, AMS 26 60]
theorem scottish_book_94.variants.rate {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (p : ℝ) :
    (p ≤ (n + k) / (3 * n) - δ → normalizedIntegral n k p ≤ 1 / (18 * δ ^ 2 * n)) ∧
      ((n + k) / (3 * n) + δ ≤ p → 1 - 1 / (18 * δ ^ 2 * n) ≤ normalizedIntegral n k p) := by
  sorry

/--
At the threshold the commentary's value `0` is wrong: for `n = 2m` and `kₙ = m` (so `t = 1/2` and
the threshold is `1/2`) the value at `p = 1/2` is exactly `1/2` for every `m`, by the symmetry
`x ↦ 1 - x ∘ π` with `π` exchanging the two halves of the coordinates. So along `n = 2m` the limit
at the threshold is `1/2`, whereas the commentary, which puts the equality case with `0`, gives `0`.
-/
@[category research solved, AMS 26 60]
theorem scottish_book_94.variants.at_threshold (m : ℕ) (hm : 0 < m) :
    normalizedIntegral (2 * m) m (1 / 2) = 1 / 2 := by
  sorry

/-- Sanity check of the normalisation: the weight has integral `2⁻ⁿ` over the whole cube. -/
@[category test, AMS 26]
theorem integral_weight_cube (n k : ℕ) :
    ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}, weight n k x = (1 / 2) ^ n := by
  have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  have h1 : ∀ i : Fin n, ∫ y in Set.Icc (0 : ℝ) 1, (if (i : ℕ) < k then y else 1 - y) = 1 / 2 := by
    intro i
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    split_ifs
    · norm_num [integral_id]
    · rw [intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
      norm_num [integral_id]
  rw [hset, volume_pi, Measure.restrict_pi_pi]
  unfold weight
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (y : ℝ) ↦ if (i : ℕ) < k then y else 1 - y)]
  simp [h1]

/-- Sanity check: for `p ≥ 1` the constraint is vacuous on the cube and the value is `1`. -/
@[category test, AMS 26]
theorem normalizedIntegral_of_one_le (n k : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    normalizedIntegral n k p = 1 := by
  have hset : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ p * n} =
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro h
    calc ∑ i, x i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (h i).2
      _ = n := by simp
      _ ≤ p * n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [normalizedIntegral, hset, integral_weight_cube, ← mul_pow]
  norm_num

/-- For `n = 1` the normalised integral is `2 ∫₀^p` of `y` (if `k ≥ 1`) or of `1 - y`
(if `k = 0`). -/
@[category test, AMS 26]
theorem normalizedIntegral_one (k : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    normalizedIntegral 1 k p = 2 * ∫ y in Set.Icc (0 : ℝ) p, (if 0 < k then y else 1 - y) := by
  have e := volume_preserving_funUnique (Fin 1) ℝ
  have hset : {x : Fin 1 → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ p * ((1 : ℕ) : ℝ)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc 0 p := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one, Nat.cast_one, mul_one,
      Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Icc]
    have : (default : Fin 1) = 0 := rfl
    rw [this]; constructor
    · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨h0, h.trans hp1⟩, h⟩
  unfold normalizedIntegral
  rw [hset]
  have hw : ∀ x : Fin 1 → ℝ, weight 1 k x =
      (fun y : ℝ ↦ if 0 < k then y else 1 - y) (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
    intro x; simp [weight]
  simp_rw [hw]
  have h := e.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun y : ℝ ↦ if 0 < k then y else 1 - y) (Set.Icc 0 p)
  convert congrArg (fun z : ℝ ↦ 2 * z) h using 1
  norm_num
  rfl

/-- Sanity check of the orientation of the weight and of the constraint: with one coordinate
carrying `x` the value is the distribution function `p²` (mean `2/3`). -/
@[category test, AMS 26]
theorem normalizedIntegral_one_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    normalizedIntegral 1 1 p = p ^ 2 := by
  rw [normalizedIntegral_one 1 hp1]
  simp only [zero_lt_one, ↓reduceIte]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp0]
  norm_num [integral_id]; ring

/-- Sanity check: with one coordinate carrying `1 - x` the value is `2p - p²` (mean `1/3`). -/
@[category test, AMS 26]
theorem normalizedIntegral_one_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    normalizedIntegral 1 0 p = 2 * p - p ^ 2 := by
  rw [normalizedIntegral_one 0 hp1]
  simp only [lt_self_iff_false, ↓reduceIte]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp0,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  norm_num [integral_id]; ring

end ScottishBook94
