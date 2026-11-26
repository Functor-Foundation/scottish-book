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

public import FormalConjecturesForMathlib.Probability.Lacunary.CharFun
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The central limit theorem for super-increasing lacunary sums

`Lacunary.tendsto_law`: if `r : ℕ → ℕ` is super-increasing from some index `m` on
(every `r k`, `k ≥ m`, exceeds `r m + ⋯ + r (k - 1)`), then the law of
`S_n(x) / √n = (∑_{k < n} sin (2π r_k x)) / √n` under Lebesgue measure on `[0, 1]` converges weakly
to the Gaussian law with mean `0` and variance `1/2`. The characteristic functions converge
(`Lacunary.tendsto_integral_exp`: Riesz products without resonances, orthogonality, Taylor
expansion; the method of Salem and Zygmund in the case without resonances), and Lévy's continuity
theorem concludes. This covers `r_k = 2^{k+1}` (Kac's problem, Problem 161 of the Scottish Book).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Complex Finset ProbabilityTheory
open scoped NNReal

namespace Lacunary

/-- The law of `S_n / √n` under Lebesgue measure on `[0, 1]`. -/
noncomputable def law (r : ℕ → ℕ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map fun x ↦ S r n x / Real.sqrt n, by
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
    exact Measure.isProbabilityMeasure_map
      ((continuous_S r n).div_const _).measurable.aemeasurable⟩

theorem law_apply (r : ℕ → ℕ) (n : ℕ) :
    (law r n : Measure ℝ) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map fun x ↦ S r n x / Real.sqrt n := rfl

/-- The Gaussian law with variance `1/2`. -/
noncomputable def gauss : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (2⁻¹ : ℝ≥0), inferInstance⟩

/-- **Central limit theorem for super-increasing lacunary sums.** -/
theorem tendsto_law {r : ℕ → ℕ} {m : ℕ} (hsup : ∀ n, SuperInc r (Ico m n)) :
    Tendsto (law r) atTop (𝓝 gauss) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  have hfm : ∀ n, Measurable fun x ↦ S r n x / Real.sqrt n :=
    fun n ↦ ((continuous_S r n).div_const _).measurable
  have e1 : ∀ n, charFun ((law r n : Measure ℝ)) t =
      ∫ x in (0 : ℝ)..1, Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I) := by
    intro n
    rw [charFun_apply_real, law_apply,
      integral_map (hfm n).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (t * y * I)).aestronglyMeasurable,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring_nf
  have e2 : charFun (gauss : Measure ℝ) t = (Real.exp (-t ^ 2 / 4) : ℂ) := by
    rw [show (gauss : Measure ℝ) = gaussianReal 0 (2⁻¹ : ℝ≥0) from rfl, charFun_gaussianReal]
    push_cast
    congr 1
    ring
  simp_rw [e1]
  rw [e2]
  exact tendsto_integral_exp r hsup t

end Lacunary
