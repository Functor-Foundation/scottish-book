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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Empirical measures of a sequence

For a sequence `x : ℕ → X` in a measurable space, `ProbabilityMeasure.empirical x n` is the
probability measure `(n + 1)⁻¹ ∑_{k ≤ n} δ_{x k}`, the uniform distribution on the first `n + 1`
terms (counted with multiplicity).

## Main statements

* `MeasureTheory.ProbabilityMeasure.empirical_apply`: the mass of a measurable set is the
  proportion of indices `k ≤ n` with `x k ∈ s`.
* `MeasureTheory.ProbabilityMeasure.integral_empirical`: integrals are averages.
-/

@[expose] public section

open Finset

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The empirical measure of `x 0, …, x n`: the average of the Dirac masses. -/
noncomputable def empirical (x : ℕ → X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n : ENNReal) + 1)⁻¹ • ∑ k ∈ range (n + 1), Measure.dirac (x k), ⟨by
    rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩⟩

theorem coe_empirical (x : ℕ → X) (n : ℕ) :
    (empirical x n : Measure X) =
      ((n : ENNReal) + 1)⁻¹ • ∑ k ∈ range (n + 1), Measure.dirac (x k) := rfl

theorem empirical_apply (x : ℕ → X) (n : ℕ) {s : Set X} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) :
    (empirical x n : Measure X) s =
      (((range (n + 1)).filter fun k ↦ x k ∈ s).card : ENNReal) / ((n : ENNReal) + 1) := by
  rw [coe_empirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  congr 1
  simp only [Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]

theorem integral_empirical [TopologicalSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] (x : ℕ → X) (n : ℕ)
    (u : BoundedContinuousFunction X ℝ) :
    ∫ y, u y ∂(empirical x n : Measure X) = (∑ k ∈ range (n + 1), u (x k)) / ((n : ℝ) + 1) := by
  rw [coe_empirical, integral_smul_measure, integral_finsetSum_measure fun k _ ↦ u.integrable _]
  simp only [integral_dirac, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  rw [ENNReal.toReal_inv]
  congr 1

end MeasureTheory.ProbabilityMeasure
