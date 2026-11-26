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
# Scottish Book Problem 178 (M. Kac)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 178 (dated
  September 11, 1938).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, Problem 178, and M. Kac,
  *A personal history of the Scottish Book* (Chapter 2 of that volume), pp. 17–18 (the remark
  under the entry says "pages 17–26", which does not match the 2015 pagination): Kac discusses
  the problem, says it is unsolved because nobody has tried, and remarks that the version of
  Cramér's theorem quoted in Problem 178 is slightly misstated.
- [Ko26] R. Koirala, *On a Problem of M. Kac on Laplace Distributions*, arXiv:2604.04882 (2026, not
  refereed): counterexamples to Kac's problem as stated, and a positive answer to a refined
  version.
-/

@[expose] public section

namespace ScottishBook178

open MeasureTheory

/-- `Φ(x, y) = 1 / (1/x + 1/y - 1)`. -/
noncomputable def Φ (x y : ℂ) : ℂ := 1 / (1 / x + 1 / y - 1)

/-- The centred Laplace law with parameter `λ > 0`: density `(λ/2) e^{-λ|x|}` (not a probability
measure for `λ ≤ 0`). -/
noncomputable def laplace (l : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (l / 2 * Real.exp (-(l * |x|)))

/--
Let `Φ(x, y) = 1/(1/x + 1/y - 1)`. Prove that if
`Φ(∫ e^{iξx} dσ₁(x), ∫ e^{iξx} dσ₂(x)) = 1/(1 + ξ²)` for all `ξ`, then `σ₁' = a₁ e^{-λ₁|x|}` and
`σ₂' = a₂ e^{-λ₂|x|}` (an analogue of Cramér's theorem).

Negative as stated (Koirala [Ko26]: e.g. the laws of `X - Y` and `Y - X` with independent
exponential `X` and `Y` of rates `1` and `2` (means `1` and `1/2`), whose characteristic functions
satisfy `1/φ₁ + 1/φ₂ = 2 + ξ²`; [Ko26, Proposition 2.1]); a refined version is positive [Ko26]
(variant `refined` below). The formula for `Φ` agrees with Kac's lecture in Mauldin (2015) and
with [Ko26]. The laws are probability measures, so the densities in the conclusion are centred
Laplace densities.
-/
@[category research solved, question, AMS 60]
theorem scottish_book_178 :
    ¬ ∀ (σ₁ σ₂ : Measure ℝ) [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂],
      (∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) →
      ∃ l₁ l₂ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ σ₁ = laplace l₁ ∧ σ₂ = laplace l₂ := by
  sorry

/-- Geometric infinite divisibility (Klebanov, Maniya and Melamed, as in [Ko26, Definition 3.1]):
for every `p ∈ (0, 1)` there is a probability measure `ν` with `φ_σ = p φ_ν / (1 - (1 - p) φ_ν)`,
i.e. `σ` is the law of a sum of `N` independent copies of a law `ν`, with `N` geometric,
`P(N = k) = p (1 - p) ^ (k - 1)`, `k ≥ 1`, independent of them. -/
def GeomInfDivisible (σ : Measure ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ∀ ξ : ℝ, charFun σ ξ = p * charFun ν ξ / (1 - (1 - p) * charFun ν ξ)

/--
Variant (Koirala's refined version [Ko26, Theorem 3.4]): if both laws are geometrically infinitely
divisible and the first characteristic function is real-valued (equivalently even, as in [Ko26];
`hΦ` is [Ko26, (2.1)], `1/φ₁ + 1/φ₂ = 2 + ξ²`), then `φⱼ(ξ) = 1 / (1 + aⱼ ξ²)` with
`aⱼ ≥ 0` and `a₁ + a₂ = 1`: centred Laplace laws, or the point mass at `0` when `aⱼ = 0`.

[Ko26, (2.2) and Theorem 3.4] states `aⱼ > 0`; but `δ₀` (with `ν = δ₀`) and the Laplace law with
parameter `1` satisfy all hypotheses (checked in `Funktor/ScottishBook178Refined.lean`), so `aⱼ = 0`
must be allowed; the proof in [Ko26] gives `aⱼ ≥ 0`. That proof uses the characterization "`φ` is
geometrically infinitely divisible iff `exp(1 - 1/φ)` is an infinitely divisible characteristic
function" ([Ko26, Theorem 3.3], after Klebanov–Maniya–Melamed and Steutel) and the uniqueness of the
Lévy–Khintchine triplet; the preprint is not refereed. Without `hreal` the statement fails: the two
laws of the counterexample above are geometrically infinitely divisible ([Ko26, Remark 3.5]). An
elementary proof without Lévy–Khintchine (positive definiteness of `1 / (1 + p ψⱼ)` with
`ψⱼ = 1/φⱼ - 1` gives the quadrilateral inequality for `ψⱼ`, and `ψ₁ + ψ₂ = ξ²` forces the
parallelogram law) is in `Funktor/ScottishBook178GID.lean`.
-/
@[category research solved, AMS 60]
theorem scottish_book_178.variants.refined (σ₁ σ₂ : Measure ℝ) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] (h₁ : GeomInfDivisible σ₁) (h₂ : GeomInfDivisible σ₂)
    (hreal : ∀ ξ : ℝ, (charFun σ₁ ξ).im = 0)
    (hΦ : ∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) :
    ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₁ + a₂ = 1 ∧ ∀ ξ : ℝ,
      charFun σ₁ ξ = 1 / (1 + a₁ * (ξ : ℂ) ^ 2) ∧ charFun σ₂ ξ = 1 / (1 + a₂ * (ξ : ℂ) ^ 2) := by
  sorry

end ScottishBook178
