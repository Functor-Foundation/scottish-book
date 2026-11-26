/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«126»
import FormalConjecturesForMathlib.Probability.InfiniteVariance

/-!
# Scottish Book Problem 126: `(∫₀¹ e^{i f / √n})ⁿ → 0` when `f ∉ L²`

Proofs for `ScottishBook126` (Khintchin's answer in the statement file, argument written in our
words). The core result, `variants.probability` on any probability space, and the finite-variance
companion live in the library module `FormalConjecturesForMathlib/Probability/InfiniteVariance.lean`
(where the proof is sketched); `variants.measurable` and the main theorem
`scottish_book_126` are its corollaries for Lebesgue measure on `[0, 1]`. The finite-variance
remark (`variants.finite_variance`) is the characteristic-function step of Mathlib's central limit
theorem.
-/

open ScottishBook126

namespace Funktor.ScottishBook126

open MeasureTheory Filter Topology Set Complex ProbabilityTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable abbrev μ₁ : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩

lemma intervalIntegral_eq_integral_μ₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₁ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- Khintchin's theorem on any probability space: the library theorem
`ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_not_memLp`. -/
theorem scottish_book_126_variants_probability.{u} :
    type_of% @ScottishBook126.scottish_book_126.variants.probability.{u} := by
  intro Ω _ μ _ f hm h2
  exact tendsto_integral_exp_div_sqrt_pow_of_not_memLp μ f hm h2

theorem scottish_book_126_variants_measurable :
    type_of% ScottishBook126.scottish_book_126.variants.measurable := by
  intro f hm h2
  simp_rw [intervalIntegral_eq_integral_μ₁]
  exact scottish_book_126_variants_probability μ₁ f hm h2

theorem scottish_book_126 : type_of% ScottishBook126.scottish_book_126 :=
  fun f hf _ h2 ↦ scottish_book_126_variants_measurable f hf.1 h2

theorem scottish_book_126_variants_finite_variance :
    type_of% ScottishBook126.scottish_book_126.variants.finite_variance := by
  intro f hf h0
  simp_rw [intervalIntegral_eq_integral_μ₁] at h0 ⊢
  exact tendsto_integral_exp_div_sqrt_pow_of_memLp μ₁ f hf h0

end Funktor.ScottishBook126
